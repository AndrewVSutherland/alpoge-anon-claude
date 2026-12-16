import P.NumberFieldAbc.FixedDegreeInequality.ArithmeticFixedDegreeCondition2
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorHJ
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax
import P.NumberFieldAbc.FixedDegreeInequality.ElimInr3
import P.NumberFieldAbc.FixedDegreeInequality.CastGtHsize
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorIndex2
import P.NumberFieldAbc.FixedDegreeInequality.AevalIdentityWittVector
import P.NumberFieldAbc.FixedDegreeInequality.ElimInr
import P.NumberFieldAbc.FixedDegreeInequality.DiagonalMonomialHsuppKey

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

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
  {a b : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)}

private lemma wittVectorGtAdd_2 (γ : ℤ) : IsLocalRingIdealCondition (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma IsLocalRingIdealCondition.mono (hΦ : Monotone Φ) (ha : IsLocalRingIdealCondition Φ ω γ a) (h : γ' ≤ γ) :
    IsLocalRingIdealCondition Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

private lemma IsLocalRingIdealCondition.add (hC : ClosedImpl (p := p) Φ ω) (ha : IsLocalRingIdealCondition Φ ω γ a) (hb : IsLocalRingIdealCondition Φ ω γ b) :
    IsLocalRingIdealCondition Φ ω γ (a + b) := (hC.1 γ a b ha hb).1

private lemma IsLocalRingIdealCondition.existsCharZeroIsAlgClosed (hC : ClosedImpl (p := p) Φ ω) (ha : IsLocalRingIdealCondition Φ ω γ a) : IsLocalRingIdealCondition Φ ω γ (-a) :=
  (hC.1 γ a a ha ha).2

private lemma IsLocalRingIdealCondition.coeffIdentity_54 (hC : ClosedImpl (p := p) Φ ω) (hΦ : Monotone Φ)
    (ha : IsLocalRingIdealCondition Φ ω γ a) (hb : IsLocalRingIdealCondition Φ ω γ' b) (h : 0 ≤ γ') : IsLocalRingIdealCondition Φ ω γ (a * b) :=
  (hC.2 γ γ' a b ha hb).mono hΦ (by linarith)

private lemma IsLocalRingIdealCondition.monotonePowZero (hC : ClosedImpl (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : IsLocalRingIdealCondition Φ ω γ b) : ∀ a : ℕ, IsLocalRingIdealCondition Φ ω γ ((1 + b) ^ a - 1)
  | 0 => by
    rw [pow_zero, sub_self]
    exact wittVectorGtAdd_2 γ
  | a + 1 => by
    have ih := IsLocalRingIdealCondition.monotonePowZero hC hΦ hγ hb a
    have e : (1 + b) ^ (a + 1) - 1 = ((1 + b) ^ a - 1) + (((1 + b) ^ a - 1) * b + b) := by ring
    rw [e]
    exact ih.add hC ((ih.coeffIdentity_54 hC hΦ hb hγ).add hC hb)

private lemma IsLocalRingIdealCondition.monotoneRange (hC : ClosedImpl (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) (hb : IsLocalRingIdealCondition Φ ω γ b) :
    ∀ n : ℕ, IsLocalRingIdealCondition Φ ω γ (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1)
  | 0 => by
    rw [zero_add, Finset.sum_range_one, pow_zero, sub_self]
    exact wittVectorGtAdd_2 γ
  | n + 1 => by
    have ih := IsLocalRingIdealCondition.monotoneRange hC hΦ hγ hb n
    have e : ∑ i ∈ Finset.range (n + 1 + 1), (-b) ^ i - 1 =
        (∑ i ∈ Finset.range (n + 1), (-b) ^ i - 1) * (-b) + (-b) := by
      rw [Finset.sum_range_succ']
      simp only [pow_succ, ← Finset.sum_mul, pow_zero]
      ring
    rw [e]
    exact (ih.coeffIdentity_54 hC hΦ (hb.existsCharZeroIsAlgClosed hC) hγ).add hC (hb.existsCharZeroIsAlgClosed hC)

private lemma IsLocalRingIdealCondition.monotoneWittVector_4 (hC : ClosedImpl (p := p) Φ ω) (hΦ : Monotone Φ)
    (hγ : 0 ≤ γ) {h : WittVector p (idealMvPowerSeries S fun _ : κ => m + 1)} (hh : IsLocalRingIdealCondition Φ ω γ h) (e : ℤ)
    (n : ℕ) : IsLocalRingIdealCondition Φ ω γ (wittVector_24 p h e (n + 1) - 1) := by
  have hA := hh.monotonePowZero hC hΦ hγ e.toNat
  have hB := (hh.monotoneRange hC hΦ hγ n).monotonePowZero hC hΦ hγ (-e).toNat
  have eq : wittVector_24 p h e (n + 1) - 1 = ((1 + h) ^ e.toNat - 1) +
      (((1 + h) ^ e.toNat - 1) *
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1) +
        ((1 + (∑ i ∈ Finset.range (n + 1), (-h) ^ i - 1)) ^ (-e).toNat - 1)) := by
    rw [wittVector_24]
    ring
  rw [eq]
  exact hA.add hC ((hA.coeffIdentity_54 hC hΦ hB hγ).add hC hB)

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

section EtaleCoordinates
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
  {Φ : ℤ → Submodule K S} {ω : (elimInr fun _ : Option ι => m + 1) → ℤ}

omit [Fact p.Prime] in
private lemma addIdentity_283 {A : Type} [CommRing A] (a W η : A) :
    a * W * (1 + η) - a = a * ((W - 1) + ((W - 1) * η + η)) := by ring

private lemma monotoneWittVector_5 (hC : ClosedImpl (p := p) Φ ω) (hΦ : Monotone Φ) (honeImpl : (1 : S) ∈ Φ 0)
    {Γ integerInProof_31 wittVector_126 : ℤ} (hω : ∀ v, ω v = p ^ v.1.2 * (Γ - 2 * v.1.2)) (hΓ : 0 ≤ Γ) (hValueNonpos_2 : wittVector_126 ≤ 0)
    (hAddNonneg_5 : 0 ≤ Γ + wittVector_126) {x : Pt p ι S} {u₁ : WittVector p S}
    (hx : ∀ l, IsLocalRingIdealCondition Φ ω integerInProof_31 (WittVector.map C (x l))) (hu : IsLocalRingIdealCondition Φ ω wittVector_126 (WittVector.map C u₁))
    (e : ι → ℤ) {δ : ℕ} (hδ : δ ≤ 1) (n : ℕ) (l : ι) :
    IsLocalRingIdealCondition Φ ω (integerInProof_31 + (Γ + wittVector_126))
      (wittVectorWittVector p m x u₁ e δ (n + 1) l - WittVector.map C (x l)) := by
  have hη : IsLocalRingIdealCondition Φ ω Γ (aevalIdentity p (fun _ : Option ι => m + 1) S (some l)) := aevalIdentityGtAdd honeImpl hω _
  have hh : IsLocalRingIdealCondition Φ ω (Γ + wittVector_126) ((δ : WittVector p (idealMvPowerSeries S fun _ : Option ι => m + 1)) *
      WittVector.map C u₁ * aevalIdentity p (fun _ : Option ι => m + 1) S none) := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [Nat.cast_zero, zero_mul, zero_mul]
      exact wittVectorGtAdd_2 _
    · rw [Nat.cast_one, one_mul, add_comm]
      exact hC.2 _ _ _ _ hu (aevalIdentityGtAdd honeImpl hω _)
  have hW := hh.monotoneWittVector_4 hC hΦ hAddNonneg_5 (e l) n
  rw [wittVectorWittVector, addIdentity_283]
  exact hC.2 _ _ _ _ (hx l) (hW.add hC ((hW.coeffIdentity_54 hC hΦ hη hΓ).add hC
    (hη.mono hΦ (by linarith))))

end EtaleCoordinates

section Expansion
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S ι : Type} [Field K] [CommRing S] [Algebra K S]

private lemma wittVectorEqShift (x : Pt p ι S) (ζ : Pt p ι (idealMvPowerSeries S fun _ : Option ι => m + 1))
    (Q : MatrixCoeffCarrier K (m + 1) ι) (J : ProjectiveVarietiesCondition fun _ : Option ι => m + 1) :
    (ev K _ (fun l => WittVector.map C (x l) + ζ l) Q).coeff J =
      ∑ I ∈ (shift p m x Q).support,
        (shift p m x Q).coeff I * (ev K _ ζ (monomial I 1)).coeff J := by
  classical
  let φ : (idealMvPowerSeries S fun _ : ι => m + 1) →ₐ[S] idealMvPowerSeries S fun _ : Option ι => m + 1 :=
    aeval fun v => (ζ v.1.1).coeff v.1.2
  let z : Pt p ι (idealMvPowerSeries S fun _ : ι => m + 1) :=
    Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) x + aevalIdentity p (fun _ : ι => m + 1) S
  have hz : shift p m x Q = ev K _ z Q := rfl
  have hC : ∀ l, WittVector.map φ.toRingHom (WittVector.map C (x l)) =
      WittVector.map C (x l) := by
    intro l
    ext n
    simp [WittVector.map_coeff, φ]
  have hcoord : ∀ v : elimInr fun _ : ι => m + 1,
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 = φ ((z v.1.1).coeff v.1.2) := by
    intro v
    have hj : v.1.2 < m + 1 := v.2
    have htrImpl : WittVector.truncate (m + 1) (WittVector.map φ.toRingHom (z v.1.1)) =
        WittVector.truncate (m + 1) (WittVector.map C (x v.1.1) + ζ v.1.1) := by
      simp only [z, Pi.add_apply, map_add]
      congr 1
      · exact congrArg _ (hC v.1.1)
      · refine TruncatedWittVector.ext fun i => ?_
        rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
          aevalIdentityEqZero i.2]
        simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        erw [aeval_X]
    have := congrArg (fun y => y.coeff ⟨v.1.2, hj⟩) htrImpl
    simp only [WittVector.coeff_truncate, WittVector.map_coeff] at this
    exact this.symm
  have hom : (aeval fun v : elimInr (fun _ : ι => m + 1) =>
      (WittVector.map C (x v.1.1) + ζ v.1.1).coeff v.1.2 : MatrixCoeffCarrier K (m + 1) ι →ₐ[K] _) =
      (φ.restrictScalars K).comp (aeval fun v => (z v.1.1).coeff v.1.2) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [aeval_X, AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply]
    exact hcoord v
  have key : ev K _ (fun l => WittVector.map C (x l) + ζ l) Q = φ (shift p m x Q) := by
    rw [hz]
    exact congrArg (fun f => f Q) hom
  rw [key]
  conv_lhs => rw [(shift p m x Q).as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [φ, ev, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_eq, coeff_C_mul]

end Expansion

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

omit [Fact p.Prime] in
private lemma logNonneg_5 {κ : Type} {γ : ℤ} (hγ : 2 * m ≤ γ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    0 ≤ Finsupp.weight
      (fun v : elimInr (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * (γ - 2 * v.1.2)) I := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  have hvImpl : v.1.2 < m + 1 := v.2
  have h : (0 : ℤ) ≤ γ - 2 * v.1.2 := by omega
  rw [nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) h)

private lemma valueNonneg_129 {K S : Type} [Field K] [CommRing S] [Algebra K S] {a : ℤ}
    {X : Submodule K S} {y : S} (h : y ∈ (if a < 0 then ⊥ else X)) (hy : y ≠ 0) :
    0 ≤ a ∧ y ∈ X := by
  split_ifs at h with ha
  · exact absurd ((Submodule.mem_bot K).1 h) hy
  · exact ⟨by omega, h⟩

omit [Fact p.Prime] in
private lemma powBoundInProof_733 {c j : ℕ} (hp : 0 < p) :
    (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1) ≤
      (c : ℝ) * ((-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) : ℤ) : ℝ) / (p : ℝ) ^ m := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have key : (c : ℝ) * (-((p : ℝ) ^ j * (-1 - 2 * (j : ℝ)))) * (p : ℝ) ^ (m + 1) -
      (c : ℝ) * (p : ℝ) ^ (j + 1) * (p : ℝ) ^ m = (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by ring
  have : 0 ≤ (c : ℝ) * p ^ j * p ^ m * p * (2 * j) := by positivity
  linarith

end Weights

theorem haMulOne : ArithmeticFixedDegreeCondition_46 := by
  intro hSLImpl hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 hsetImpl hu₁ finrankLog_3
    J hJImpl
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, -, ⟨-, a', hAnalyticAtEqAnalyticAtWeierstrass, ha'⟩, hx, -⟩ := hsetImpl
  have hWittVector_10 : u₁ = a' := by
    calc u₁ = u₁ * (u * a') := by rw [hAnalyticAtEqAnalyticAtWeierstrass, mul_one]
      _ = (u * u₁) * a' := by ring
      _ = a' := by rw [hu₁, one_mul]
  rw [← hWittVector_10] at ha'
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
  obtain ⟨hmono, honeImpl, hHmono_16, -, -, -, -, -⟩ := hSLImpl p K (m + 1) η S w
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set n := (θ + 1) * p ^ m with hn
  let ζ : Pt p ι (idealMvPowerSeries S fun _ : Option ι => m + 1) := fun l =>
    wittVectorWittVector p m x u₁ e δ (n + 1) l - WittVector.map C (x l)
  have hP : arithmeticFixedDegree_2 p m Q x u₁ e δ (n + 1) =
      ev K _ (fun l => WittVector.map C (x l) + ζ l) Q := by
    have hptImpl : wittVectorWittVector p m x u₁ e δ (n + 1) =
        fun l => WittVector.map C (x l) + ζ l := by
      funext l
      exact (add_sub_cancel _ _).symm
    rw [arithmeticFixedDegree_2, hptImpl]
  rw [hP, wittVectorEqShift]
  refine Submodule.sum_mem _ fun I _ => ?_
  by_cases h0 : (ev K _ ζ (monomial I 1)).coeff J = 0
  · rw [h0, mul_zero]
    exact zero_mem _
  let ω : (elimInr fun _ : Option ι => m + 1) → ℤ := fun v =>
    (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)
  have hFinsuppEqIndex_2 : Finsupp.weight ω J = (index p m Γ J : ℤ) := (finsuppEqIndex (by omega) J).symm
  have hJ' : (index p m Γ J : ℤ) < θ * (p : ℤ) ^ m := by exact_mod_cast hJImpl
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
  obtain ⟨hWittVector_21, hWittVector_25, hsub₁⟩ := hSub p m K S (Option ι) Φ₁ ω hΦ₁ hCardEqBy_28 hAddEqBy_23
  have hC₁ : ClosedImpl (p := p) Φ₁ ω := ⟨hWittVector_21, hWittVector_25⟩
  have hWittVectorIdentity_17 : ∀ s : WittVector p S, IsLocalRingIdealCondition Φ₁ ω 0 (WittVector.map C s) := fun s =>
    wittVectorGtAdd fun j _ => by
      have h1 := pow_nonneg (Int.natCast_nonneg p) j
      have h2 := Int.natCast_nonneg j
      have hnn : ¬ (-((p : ℤ) ^ j * (0 - 2 * j)) < 0) := by nlinarith
      simp only [Φ₁, hnn, ↓reduceIte]
      exact Submodule.mem_top
  have hζ₁ : ∀ l, IsLocalRingIdealCondition Φ₁ ω Γ (ζ l) := fun l =>
    (monotoneWittVector_5 hC₁ hΦ₁ hCardEqBy_28 (fun _ => rfl) (by positivity) le_rfl (by positivity)
      (fun l => hWittVectorIdentity_17 _) (hWittVectorIdentity_17 _) e hδ1 n l).mono hΦ₁ (by simp)
  have hv₁ := hsub₁ ι (fun _ => (Γ : ℤ)) ζ hζ₁ I J
  beta_reduce at hv₁
  obtain ⟨hValueNonneg_177, -⟩ := valueNonneg_129 hv₁ h0
  have hI := finsuppEqIndex (p := p) (κ := ι) (by omega : 2 * m ≤ Γ) I
  rw [← hI] at hValueNonneg_177
  have hle : (index p m Γ I : ℤ) < θ * (p : ℤ) ^ m := by linarith
  have hlowImpl : (shift p m x Q).coeff I ∈ 𝔅 := finrankLog_3 I (by exact_mod_cast hle)
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  let Φ₂ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else submoduleInProof_17 p K (m + 1) w ((c : ℝ) * a / (p : ℝ) ^ m)
  have hΦ₂ : Monotone Φ₂ := by
    intro a b hab
    simp only [Φ₂]
    split_ifs
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · exact hmono (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) (Nat.cast_nonneg c)) hp0.le)
  have hWittVector_14 : (1 : S) ∈ Φ₂ 0 := by simpa [Φ₂] using honeImpl
  have hAddEqBy_29 : ∀ a b, Φ₂ a * Φ₂ b ≤ Φ₂ (a + b) := by
    intro a b
    by_cases ha : a < 0
    · simp [Φ₂, ha]
    by_cases hb : b < 0
    · simp [Φ₂, hb]
    have hab : ¬ a + b < 0 := by omega
    simp only [Φ₂, ha, hb, hab, ↓reduceIte]
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    have e : (c : ℝ) * ((a + b : ℤ) : ℝ) / (p : ℝ) ^ m = c * a / p ^ m + c * b / p ^ m := by
      push_cast
      ring
    rw [e]
    exact hHmono_16 _ _ y z hy hz
  obtain ⟨hWittVector_34, hWittVector_32, hTotalDegreeEqBy_3⟩ := hSub p m K S (Option ι) Φ₂ ω hΦ₂ hWittVector_14 hAddEqBy_29
  have hC₂ : ClosedImpl (p := p) Φ₂ ω := ⟨hWittVector_34, hWittVector_32⟩
  have hWittVector_13 : ∀ s : WittVector p S, OfEquivEquivCondition p K (m + 1) w c s →
      IsLocalRingIdealCondition Φ₂ ω (-1) (WittVector.map C s) := fun s hs => wittVectorGtAdd fun j hj => by
    have h1 := pow_nonneg (Int.natCast_nonneg p) j
    have h2 := Int.natCast_nonneg j
    have hnn : ¬ (-((p : ℤ) ^ j * (-1 - 2 * j)) < 0) := by nlinarith
    simp only [Φ₂, hnn, ↓reduceIte]
    exact hmono (powBoundInProof_733 hp) (hs j (by omega))
  have hζ₂ : ∀ l, IsLocalRingIdealCondition Φ₂ ω (-1 + ((Γ : ℤ) + -1)) (ζ l) := fun l =>
    monotoneWittVector_5 hC₂ hΦ₂ hWittVector_14 (fun _ => rfl) (by positivity) (by norm_num) (by omega)
      (fun l => hWittVector_13 _ (hx l).1) (hWittVector_13 _ ha') e hδ1 n l
  have hv₂ := hTotalDegreeEqBy_3 ι (fun _ => -1 + ((Γ : ℤ) + -1)) ζ hζ₂ I J
  beta_reduce at hv₂
  obtain ⟨-, hCoordMemMaxContactIdeal_2⟩ := valueNonneg_129 hv₂ h0
  have hw₀ := logNonneg_5 (p := p) (κ := ι) (γ := -1 + ((Γ : ℤ) + -1)) (by omega) I
  have hA : ((Finsupp.weight ω J - Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) ≤ θ * (p : ℝ) ^ m := by
    have : Finsupp.weight ω J - Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) =>
        (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I ≤ θ * (p : ℤ) ^ m := by linarith
    exact_mod_cast this
  have hθ : c * θ ≤ (c + k + 2) ^ 5 := by
    calc c * θ ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c + k + 2) ^ 2 := (sq _).symm
      _ ≤ (c + k + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hdegImpl : (c : ℝ) * ((Finsupp.weight ω J - Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * (-1 + ((Γ : ℤ) + -1) - 2 * v.1.2)) I : ℤ) : ℝ) / (p : ℝ) ^ m ≤
      (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp0]
    calc (c : ℝ) * _ ≤ c * (θ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg c)
      _ = ((c * θ : ℕ) : ℝ) * (p : ℝ) ^ m := by push_cast; ring
      _ ≤ (((c + k + 2) ^ 5 : ℕ) : ℝ) * (p : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hθ) hp0.le
  exact Submodule.mul_mem_mul hlowImpl (hmono hdegImpl hCoordMemMaxContactIdeal_2)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.WittVectorMethod.Core (rowInProof)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

lemma ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_9 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {m c N θ δ : ℕ}
    {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (u u₁ : WittVector p S) (hu : OfEquivEquivCondition p K (m + 1) w c u) (hu₁ : OfEquivEquivCondition p K (m + 1) w c u₁)
    (hδ : δ = 0 ∨ δ = 1) :
    ∀ j ≤ θ, u.coeff 0 ^ (N * p ^ m) * ((δ : S) * u₁.coeff 0 ^ p ^ m) ^ j ∈
      submoduleInProof_17 p K (m + 1) w (((N + θ) * c : ℕ) : ℝ) := by
  intro j hj
  obtain ⟨hmono, -, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  have hCoeffEqBy_5 := ConstantCoeffApplyTeichmullerTheory.powMemMul_6 hSLImpl (m + 1) w (ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_5 hSLImpl m c w hu) N
  have hInlIdentity_5 : (δ : S) ∈ submoduleInProof_17 p K (m + 1) w 0 := by
    have := ConstantCoeffApplyTeichmullerTheory.addMembership_4 hSLImpl (K := K) m w δ
    simpa using this
  have hr := hmul _ _ _ _ hInlIdentity_5 (ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_5 hSLImpl m c w hu₁)
  have hrj := ConstantCoeffApplyTeichmullerTheory.powMemMul_6 hSLImpl (m + 1) w hr j
  rw [← pow_mul, mul_comm (p ^ m) N] at hCoeffEqBy_5
  refine hmono ?_ (hmul _ _ _ _ hCoeffEqBy_5 hrj)
  have : (j : ℝ) ≤ θ := by exact_mod_cast hj
  push_cast
  nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]

theorem arithmeticFixedDegree_18 : ArithmeticFixedDegreeCondition_40 := by
  intro hSLImpl hSub p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w 𝔅 hsetImpl hu1 hlowImpl
    J hJImpl
  classical
  obtain ⟨hΓ, hk, -, hT, hδ, ht, hxu, -, hUuImpl, hUx, -⟩ := hsetImpl
  obtain ⟨R, aevalCoeff_5, hR⟩ := hT
  have hWittVector_9 : δ = 0 ∨ δ = 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hεδ : ε = 0 ∨ δ = 0 := by
    rcases hδ with ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hu0 : IsUnit (u.coeff 0) := by
    have := congrArg (fun z => WittVector.constantCoeff z) hu1
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hx : ∀ l, IsUnit ((x l).coeff 0) := fun l => by
    obtain ⟨-, a', ha', -⟩ := hUx l
    have := congrArg (fun z => WittVector.constantCoeff z) ha'
    simp only [map_mul, map_one, WittVector.constantCoeff_apply] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  have hu₁ : OfEquivEquivCondition p K (m + 1) w c u₁ := by
    obtain ⟨-, a', ha', hHa_2⟩ := hUuImpl
    have : a' = u₁ := by
      calc a' = (u₁ * u) * a' := by rw [mul_comm u₁ u, hu1, one_mul]
        _ = u₁ := by rw [mul_assoc, ha', mul_one]
    rwa [← this]
  have hmono := (hSLImpl p K (m + 1) η S w).1
  set B := (θ + 1) * p ^ m with hB
  set SubmoduleCardCondition_3 := arithmeticFixedDegree_2 p m Q x u₁ e δ (B + 1) with hKC
  set F : Polynomial ℤ := (1 + Polynomial.X) ^ (N + D * ∑ l, (-e l).toNat) *
    (∑ i ∈ Finset.range (B + 1), (-Polynomial.X) ^ i) ^ (D * ∑ l, (e l).toNat) with hArgIdentity
  have hF : F.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hArgIdentity]
    simp [Polynomial.eval_finset_sum, ConstantCoeffApplyTeichmullerTheory.rangeEqOne_2 (Nat.succ_pos B)]
  have key := ConstantCoeffApplyTeichmullerTheory.idealQuotient_2 (θ := θ) (N := N) (D := D) hSub hΓ Q e R hR x u' t u u₁
    hu1 hx hu0 ht hxu hεδ hWittVector_9
  have hcoefImpl := ConstantCoeffApplyTeichmullerTheory.coeffEqZero_8 (Ideal.Quotient.eq.mp key) hJImpl
  rw [coeff_sub, sub_eq_zero, coeff_C_mul] at hcoefImpl
  have hL := ConstantCoeffApplyTeichmullerTheory.polynomialEval_3 hSLImpl (by omega) w 𝔅 (((c + k + 2) ^ 5 : ℕ) : ℝ)
    (((N + θ) * c : ℕ) : ℝ) _ _ F hF SubmoduleCardCondition_3 J hJImpl hlowImpl
    (ConstantCoeffApplyTeichmullerTheory.coeffMemAdd_9 hSLImpl w u u₁ hUuImpl.1 hu₁ hWittVector_9)
  have hW := ConstantCoeffApplyTeichmullerTheory.elimInrMemSubmodule (b := B) (D := D) (θ := θ) hWittVector_9 R aevalCoeff_5 u u' t y J
    (lt_of_le_of_lt (ConstantCoeffApplyTeichmullerTheory.finsuppWeightLeIndex hΓ J) hJImpl)
  rw [hcoefImpl] at hL
  have hsplit : u.coeff 0 ^ (N * p ^ m) * SubmoduleCardCondition_3.coeff J =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
          (ConstantCoeffApplyTeichmullerTheory.elimInr_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J -
        ((∏ l, (x l).coeff 0 ^ (D * p ^ m)) *
          (ConstantCoeffApplyTeichmullerTheory.elimInr_24 p m B δ D R u u' fun l => (t l).coeff 0).coeff J - u.coeff
              0 ^ (N * p ^ m) * SubmoduleCardCondition_3.coeff J) := by
    rw [Finset.prod_pow]; ring
  rw [hsplit]
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_span_singleton_self _) ((hSLImpl p K (m + 1) _ S _).1 ?_ hW)))
        (Submodule.mem_sup_right
      (mul_le_mul' le_rfl (hmono ?_) hL))
  · have h4 : 2 ^ 4 ≤ (k + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 * (k + 2) ≤ (k + 2) ^ 5 := by rw [pow_succ]; nlinarith
    exact_mod_cast (show k + θ + 1 ≤ (k + 2) ^ 5 by omega)
  · have h1 : k ≤ (c + k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (c + k + 2))
    have h2 : (N + θ) * c ≤ (c + k + 2) ^ 5 * (c + k + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (c + k + 2) ^ 5 + (N + θ) * c ≤ (c + k + 2) ^ 6 := by
      rw [show (c + k + 2) ^ 6 = (c + k + 2) ^ 5 * (c + k + 1) + (c + k + 2) ^ 5 by ring]; omega
    exact_mod_cast h3

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

theorem spanLin : ArithmeticFixedDegreeCondition_16 := fun span sub lin =>
  arithmeticFixedDegreeMap span
    (powPosOut_3 span lin (aevalIdentityWittVector_2 sub)
        (hmonoOut span sub (subsingletonOrNontrivialCoeff span sub)))
    (haMulOne span sub) (arithmeticFixedDegree_18 span sub)

end Arithmetic.FixedDegree
