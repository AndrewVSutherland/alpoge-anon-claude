module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ClsPadicValRat

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.IntegerPointTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.RationalPointInProof

namespace HomSuccSubOneTheory
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatrixCoeffCarrier K n ι :=
  (aevalIdentity p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def wittVector_63 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem wittVectorEqCoeff_22 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_63 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem sMemSubmodule {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatrixCoeffCarrier K n ι} (h : A ∈ submoduleDep p _ K ω x) (hxy : x ≤ y) :
    A ∈ submoduleDep p _ K ω y := depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hxy

def numberFieldEqOne {ι : Type} (hn : 0 < n) (l : ι) : elimInr fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem aevalIdentityIdentity_51 {ι : Type} (hn : 0 < n) (l : ι) :
    (aevalIdentity p (fun _ : ι => n) K l).coeff 0 = (X (numberFieldEqOne hn l) : MatrixCoeffCarrier K n ι) := dif_pos hn

theorem aevalIdentityEqCoeff_8 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x ((aevalIdentity p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [aevalIdentityIdentity_51 hn, depEqCoeff]
  rfl

theorem coeffIdentity_9 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x (grpOverInr p K n l) = wittVector_63 p n S (x l) := by
  rw [grpOverInr, map_pow, aevalIdentityEqCoeff_8 hn, wittVectorEqCoeff_22]

theorem submoduleDepMembership_3 {ι : Type} (hn : 0 < n) (l : ι) : grpOverInr p K n l ∈ submoduleDep p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [grpOverInr, aevalIdentityIdentity_51 hn, X_pow_eq_monomial]
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [natDegreeBound, numberFieldEqOne, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

theorem prodMemDep_2 {ι α : Type} (s : Finset α) (A : α → MatrixCoeffCarrier K n ι) (d : α → ℝ) (h : ∀ a ∈ s, A a ∈ submoduleDep p _ K 1 (d a)) :
    ∏ a ∈ s, A a ∈ submoduleDep p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powMemDep (Submodule.zero_mem (submoduleDep p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulMemDep (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem aevalMemSubmoduleDep_2 {ι : Type} (hn : 0 < n) {F : MvPolynomial ι ℤ} {c : ℕ} (hF : F.totalDegree ≤ c) :
    aeval (grpOverInr p K n) F ∈ submoduleDep p (fun _ : ι => n) K 1 c := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine zsmul_mem (sMemSubmodule (prodMemDep_2 _ _ (fun l => (a l : ℝ) * 1) fun l _ => powMemDep (submoduleDepMembership_3 hn l) _) ?_) _
  have := (le_totalDegree ha).trans hF
  simp only [mul_one]
  exact_mod_cast this

theorem mvPolynomialIdentity_7 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A) (F : MvPolynomial ι ℤ) :
    f (aeval x F) = aeval (fun l => f (x l)) F := by
  have : f.comp (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom = (aeval fun l => f (x l) : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp
  exact DFunLike.congr_fun this F

theorem subfieldEqAeval_3 {ι S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : ι → WittVector p S) (F : MvPolynomial ι ℤ) :
    mvPolynomialWittVector p (ResidueGeometry.PrimeFieldClosure p) x (up p F) = aeval x F := by
  have : (mvPolynomialWittVector p (ResidueGeometry.PrimeFieldClosure p) x).comp (MvPolynomial.map (Int.castRingHom _)) =
      (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [mvPolynomialWittVector]
  exact DFunLike.congr_fun this F

theorem denInlGt {α β S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] [CharP S p] (hn : 0 < n) (x : Pt p (α ⊕ β) S)
    (F : MvPolynomial α ℤ) :
    ev (ResidueGeometry.PrimeFieldClosure p) _ x (aevalIdentityInl p (ResidueGeometry.PrimeFieldClosure p) n (β := β) (up p F)) = wittVector_63 p n S (aeval (x ∘ .inl) F) := by
  rw [aevalIdentityInl, subfieldEqAeval_3, map_pow, wittVectorEqCoeff_22]
  congr 1
  have h₁ := mvPolynomialIdentity_7 ((ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : α ⊕ β => n) x).toRingHom.comp WittVector.constantCoeff)
    (fun a => aevalIdentity p (fun _ : α ⊕ β => n) (ResidueGeometry.PrimeFieldClosure p) (.inl a)) F
  have h₂ := mvPolynomialIdentity_7 (WittVector.constantCoeff (p := p) (R := S)) (x ∘ .inl) F
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  congr 2
  funext a
  exact aevalIdentityEqCoeff_8 hn x _

theorem baseIntermediateFieldMem {ι : Type} {A : MatrixCoeffCarrier K n ι} {c : ℝ} (t₀ : ℝ) (h : A ∈ submoduleDep_2 p _ K 1 c) :
    A ∈ submoduleDep p _ K (fun _ => t₀) (t₀ * c) := by
  refine depIffSupport.2 fun a ha => le_of_eq ?_
  rw [← depIffSupport_2.1 h a ha]
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

variable {σ ν ζ φ : Type}

def inlInr_26 (σ ν : Type) (f : Option φ) : Option ζ → LeadInlCarrier σ ν φ ⊕ MvPolynomialInlCarrier ζ φ :=
  fun o => o.elim (.inl (.inr (.inl f))) fun w => .inr (.inl (f, w))

theorem injectiveInlInr (f : Option φ) : Function.Injective (inlInr_26 σ ν (ζ := ζ) f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [inlInr_26]

def mvPolynomialInProof_688 [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ :=
  rename .inl (hom k D) * (subgroupEquivEval bi σ none *
    (X (.inl none) * (∏ f : φ, X (.inr (.inl (some f)))) * ∏ f : φ, X (.inr (.inr (f, 0)))))

theorem mvPolynomialIdentity_354 [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) :
    mvPolynomialInProof_238 k D bi = mvPolynomialInProof_688 k D bi * X (.inr (.inl none)) := by
  rw [mvPolynomialInProof_238, mvPolynomialInProof_688, optionEquivLeftEqZero, Fintype.prod_option]
  ring

theorem mvPolynomialLeCard_14 [Fintype φ] {k : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (h : (hom k D).totalDegree ≤ k) :
    (mvPolynomialInProof_688 k D bi).totalDegree ≤ k + 2 + 2 * Fintype.card φ := by
  have prod : ∀ g : φ → LeadInlCarrier σ ν φ, (∏ f : φ, (X (g f) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ)).totalDegree ≤ Fintype.card φ :=
    fun g => (totalDegree_finset_prod _ _).trans (by simp)
  have h₀ := (totalDegree_rename_le (Sum.inl : _ → LeadInlCarrier σ ν φ) (hom k D)).trans h
  have h₁ := prod fun f => .inr (.inl (some f))
  have h₂ := prod fun f => .inr (.inr (f, 0))
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add h₀ ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X _).le h₁)) h₂))))).trans (by omega)

theorem valuationIdentity_4 [Fintype φ] [DecidableEq φ] (hH : MvPolynomialTotalDegreeCondition_30) {k a : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} {bi : Option φ → ν} (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) {S : Type} [Field S] [CharP S p] (x : Pt p (LeadInlCarrier σ ν φ ⊕ MvPolynomialInlCarrier ζ φ) S)
    (h0 : (aeval (x ∘ .inl) (mvPolynomialInProof_238 k D bi)).coeff 0 ≠ 0)
    (hr : ∀ l, aeval (x ∘ .inl) (mvPolynomialInProof_238 k D bi) * x (.inr l) = aeval (x ∘ .inl) (mvPolynomialInProof_189 k a D b bi l)) :
    ∃ (t : Pt p (σ ⊕ ν) S) (y : Option φ → Pt p ζ S), (x (.inl (.inl none))).coeff 0 ≠ 0 ∧
      (x (.inl (.inl (some (.inr (bi none)))))).coeff 0 ≠ 0 ∧ (∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0) ∧
      (aeval t D).coeff 0 ≠ 0 ∧ (∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l) ∧
      (∀ f w, x (.inr (.inl (f, w))) = x (.inl (.inr (.inl f))) * y f w ∧ aeval t D * y f w = aeval t (b f w)) ∧
      ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
          x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) * x (.inl (.inr (.inl none))) ^ a ∧
        x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) =
          1 - x (.inl (.inr (.inr (f, 2)))) * x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ a := by
  have ne : ∀ {y : WittVector p S}, y.coeff 0 ≠ 0 → y ≠ 0 := fun h e => h (by rw [e, WittVector.zero_coeff])
  have left : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → y.coeff 0 ≠ 0 := fun h =>
    left_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have right : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → z.coeff 0 ≠ 0 := fun h =>
    right_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have split : ∀ f, aeval (x ∘ .inl) (optionEquivLeftEqZero σ ν (Finset.univ : Finset φ)) =
      aeval (x ∘ .inl) (optionEquivLeftEqZero σ ν (Finset.univ.erase f)) * x (.inl (.inr (.inr (f, 0)))) := fun f => by
    rw [optionEquivLeftEqZero, optionEquivLeftEqZero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    simp only [map_mul, aeval_X, Function.comp]
    ring
  simp only [mvPolynomialInProof_238, map_mul, aeval_rename, subgroupEquivEval, aeval_X] at h0 hr
  have hm := right (right h0)
  have hm' := hm
  rw [optionEquivLeftEqZero, map_mul, map_mul, aeval_X] at hm'
  have hN := left (left hm')
  have hβ := left (right h0)
  have hn : ∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0 := fun f => by
    have := right (left hm')
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), map_mul, aeval_X] at this
    exact left this
  obtain ⟨N', hN'⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hN).exists_right_inv
  choose n' hn' using fun f => (WittVector.isUnit_of_coeff_zero_ne_zero _ (hn f)).exists_right_inv
  simp only [Function.comp] at hN' hN hβ
  have ht : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * (N' * x (.inl (.inl (some l)))) := fun l => by
    rw [← mul_assoc, hN', one_mul]
  have hom' : ∀ F : MvPolynomial (σ ⊕ ν) ℤ, F.totalDegree ≤ k → aeval ((x ∘ .inl) ∘ .inl) (hom k F) =
      x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) F :=
    fun F hF => ((hH _ k).1 F hF).2.2 _ _ _ ht
  have isHomogeneousTotalDegree_4 := left h0
  refine ⟨fun l => N' * x (.inl (.inl (some l))), fun f w => n' f * x (.inr (.inl (f, w))), hN, hβ, hn,
    right (hom' D hD ▸ isHomogeneousTotalDegree_4), ht, fun f w => ⟨by rw [← mul_assoc, hn', one_mul], ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · have h := hr (.inl (f, w))
    simp only [mvPolynomialInProof_189, map_mul, aeval_rename, subgroupEquivEval, aeval_X, hom' D hD, hom' _ (hb f w), Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (ne hN)) (mul_ne_zero (ne hβ) (ne hm))) ?_
    simp only [Function.comp]
    linear_combination n' f * h + x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) (b f w) *
      x (.inl (.inl (some (.inr (bi none))))) * aeval (x ∘ .inl) (optionEquivLeftEqZero σ ν (Finset.univ : Finset φ)) * hn' f
  · have h := hr (.inr (f, 0))
    simp only [mvPolynomialInProof_189, map_mul, map_pow, aeval_rename, subgroupEquivEval, aeval_X, if_true, split f, Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (ne isHomogeneousTotalDegree_4) (ne (left (split f ▸ hm)))) ?_
    linear_combination h
  · have h := hr (.inr (f, 1))
    simp only [mvPolynomialInProof_189, map_mul, map_pow, map_sub, map_one, aeval_rename, subgroupEquivEval, aeval_X, one_ne_zero, if_false, split f,
      Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ne isHomogeneousTotalDegree_4) (ne (left (split f ▸ hm)))) (ne hβ)) ?_
    linear_combination h

def bound (c n k : ℕ) : ℕ := n * k * (k + 3 + 2 * c) + 2

theorem inrMemSubmoduleDep (hT : BallEtaleSizedIteratesData) (hH : MvPolynomialTotalDegreeCondition_30) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] {k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (Q₀ : MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n σ) (R : Option φ → MatrixCoeffCarrier (ResidueGeometry.PrimeFieldClosure p) n ζ) (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) (hQ : Q₀ ≠ 0) (realInProof_53 : Q₀ ∈ submoduleDep p _ _ 1 k)
    (hR : ∀ f, R f ∈ submoduleDep p _ _ 1 k ∧ SubfieldIsUnitCondition p n D (b f) (bi f) Q₀ (R f)) :
    ∃ P, DegSubmoduleDepLocDenData p (ResidueGeometry.PrimeFieldClosure p) n (up p (mvPolynomialInProof_238 k D bi)) (fun l => up p (mvPolynomialInProof_189 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) (bound (Fintype.card φ) n k) P ∧
      ∀ (τ : LeadInlCarrier σ ν φ ⊕ MvPolynomialInlCarrier ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ submoduleDep p _ _ τ (t₀ * (n * k : ℕ)) := by
  obtain ⟨-, -, -, hdiscInProof_3, relativeFormAvoidsCenters⟩ := hT p (ResidueGeometry.PrimeFieldClosure p) n
  choose R' hPowIdentity_361 _ hR' using fun f => relativeFormAvoidsCenters k (R f) hn (hR f).1
  obtain ⟨Q', hPullEqBy_2, hPolynomialIdentity_5, hQ'⟩ := relativeFormAvoidsCenters k Q₀ hn realInProof_53
  obtain ⟨a, ha⟩ : ∃ a, n * k = a + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hk).ne'
  have jMemPts := fun f : Option φ => hdiscInProof_3 (inlInr_26 σ ν (ζ := ζ) f) (injectiveInlInr f)
  have inj : Function.Injective fun s : Option σ => (.inl (.inl (s.map .inl)) : LeadInlCarrier σ ν φ ⊕ MvPolynomialInlCarrier ζ φ) := by
    rintro (_ | s) (_ | s') h <;> simp_all
  have hPullIdentity_8 : ∀ f, pull p _ n (inlInr_26 σ ν f) (R' f) ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 (n * k : ℕ) := fun f =>
    (jMemPts f).1 1 _ _ (depIffSupport.2 fun c hc => (depIffSupport_2.1 (hPowIdentity_361 f) c hc).le)
  have factorialBound : n * k + 2 ≤ bound (Fintype.card φ) n k := by
    rw [bound]
    nlinarith [Nat.zero_le (n * k * (k + 2 + 2 * Fintype.card φ))]
  have val : ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] [CharP S p] (x : Pt p (LeadInlCarrier σ ν φ ⊕ MvPolynomialInlCarrier ζ φ) S),
      (mvPolynomialWittVector p (ResidueGeometry.PrimeFieldClosure p) (x ∘ .inl) (up p (mvPolynomialInProof_238 k D bi))).coeff 0 ≠ 0 →
      (∀ l, mvPolynomialWittVector p (ResidueGeometry.PrimeFieldClosure p) (x ∘ .inl) (up p (mvPolynomialInProof_238 k D bi)) * x (.inr l) =
        mvPolynomialWittVector p (ResidueGeometry.PrimeFieldClosure p) (x ∘ .inl) (up p (mvPolynomialInProof_189 k (n * k) D b bi l))) →
      ∃ (q : S) (r : Option φ → S), wittVector_63 p n S (x (.inl (.inl (some (.inr (bi none)))))) ≠ 0 ∧
        ev _ _ x (pull p _ n (fun s : Option σ => .inl (.inl (s.map .inl))) Q') =
          wittVector_63 p n S (x (.inl (.inl none))) ^ (n * k) * q ∧
        (∀ f, ev _ _ x (pull p _ n (inlInr_26 σ ν f) (R' f)) = wittVector_63 p n S (x (.inl (.inr (.inl f)))) ^ (n * k) * r f ∧
          wittVector_63 p n S (x (.inl (.inl none))) * q = wittVector_63 p n S (x (.inl (.inl (some (.inr (bi f)))))) * r f) ∧
        ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) *
              x (.inl (.inr (.inl none))) ^ (n * k) ∧
          x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) = 1 - x (.inl (.inr (.inr (f, 2)))) *
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ (n * k) := by
    intro S _ _ _ x h0 hr
    simp only [subfieldEqAeval_3] at h0 hr
    obtain ⟨t, y, hN, hβ, hn', hDt, ht, hy, hlinImpl⟩ := valuationIdentity_4 hH hD hb x h0 hr
    refine ⟨ev _ _ (fun l => t (.inl l)) Q₀, fun f => ev _ _ (y f) (R f), pow_ne_zero _ hβ, ?_, fun f => ⟨?_, ?_⟩, hlinImpl⟩
    · rw [(hdiscInProof_3 _ inj).2.2.1]
      exact hQ' S _ _ hN fun w => ht (.inl w)
    · rw [(jMemPts f).2.2.1]
      exact hR' f S _ _ (hn' f) fun w => (hy f w).1
    · rw [(hR f).2 S t (y f) (Ne.isUnit hDt) fun w j _ => congrArg (·.coeff j) (hy f w).2, ht, map_mul, mul_assoc]
      rfl
  refine ⟨pull p _ n (inlInr_26 σ ν none) (R' none), ⟨sMemSubmodule (hPullIdentity_8 none) (Nat.cast_le.2 (by omega)), fun f => ?_, ?_⟩,
    fun τ t₀ h₁ h₂ => (jMemPts none).1 τ _ _ ?_⟩
  · refine ⟨grpOverInr p _ n (.inl (.inr (.inr (f, 2)))) * grpOverInr p _ n (.inr (.inr (f, 0))) *
      pull p _ n (inlInr_26 σ ν (some f)) (R' (some f)) +
        grpOverInr p _ n (.inr (.inr (f, 1))) * pull p _ n (inlInr_26 σ ν none) (R' none), ?_, ?_⟩
    · have isUnitLead : ((n * k : ℕ) : ℝ) + 2 ≤ bound (Fintype.card φ) n k := by exact_mod_cast factorialBound
      exact add_mem (sMemSubmodule (mulMemDep (mulMemDep (submoduleDepMembership_3 hn _) (submoduleDepMembership_3         hn _)) (hPullIdentity_8 _)) (by linarith))
        (sMemSubmodule (mulMemDep (submoduleDepMembership_3 hn _) (hPullIdentity_8 _)) (by linarith))
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
      obtain ⟨q, r, hβ, -, hr', hlinImpl⟩ := val S x h0 hr
      have hA := congrArg (wittVector_63 p n S) (hlinImpl f).1
      have hμ := congrArg (wittVector_63 p n S) (hlinImpl f).2
      simp only [map_mul, map_pow, map_sub, map_one] at hA hμ
      have hu : ev _ _ x (aevalIdentityInl_2 p (ResidueGeometry.PrimeFieldClosure p) n (β := MvPolynomialInlCarrier ζ φ) (.inr (.inr (f, 0)) : LeadInlCarrier σ ν φ)) = _ :=
        coeffIdentity_9 hn x (.inl (.inr (.inr (f, 0))))
      simp only [map_mul, map_sub, map_add, coeffIdentity_9 hn, hu, (hr' none).1, (hr' (some f)).1]
      refine mul_left_cancel₀ hβ ?_
      linear_combination (-(wittVector_63 p n S (x (.inl (.inr (.inr (f, 2))))) *
          wittVector_63 p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) * r (some f))) * hA -
        (wittVector_63 p n S (x (.inl (.inl (some (.inr (bi none)))))) * wittVector_63 p n S (x (.inl (.inr (.inl none)))) ^ (n * k) *
          r none) * hμ +
        (wittVector_63 p n S (x (.inl (.inr (.inr (f, 2))))) * wittVector_63 p n S (x (.inl (.inr (.inr (f, 1))))) *
          wittVector_63 p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) *
          wittVector_63 p n S (x (.inl (.inr (.inl none)))) ^ (n * k)) * ((hr' (some f)).2 - (hr' none).2)
  · refine ⟨Q', (n * k : ℕ), aeval (grpOverInr p _ n) (mvPolynomialInProof_688 k D bi) ^ (n * k) * grpOverInr p _ n (.inl none) ^ a *
      grpOverInr p _ n (.inl (some (.inr (bi none)))), n * k, by omega, hPolynomialIdentity_5 hQ, hPullEqBy_2, Nat.cast_le.2 (by omega), ?_, ?_⟩
    · refine sMemSubmodule (mulMemDep (mulMemDep (powMemDep (aevalMemSubmoduleDep_2 hn (mvPolynomialLeCard_14 bi ((hH _ k).1 D hD).1)) _)
        (powMemDep (submoduleDepMembership_3 hn _) _)) (submoduleDepMembership_3 hn _)) ?_
      have : n * k * (k + 2 + 2 * Fintype.card φ) + a * 1 + 1 ≤ bound (Fintype.card φ) n k := by
        rw [bound]
        nlinarith
      exact_mod_cast this
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
      obtain ⟨q, r, -, hq, hr', -⟩ := val S x h0 hr
      have hc : ev (ResidueGeometry.PrimeFieldClosure p) _ (x ∘ .inl) (aeval (grpOverInr p (ResidueGeometry.PrimeFieldClosure p) n) (mvPolynomialInProof_688 k D bi)) =
          wittVector_63 p n S (aeval (x ∘ .inl) (mvPolynomialInProof_688 k D bi)) := by
        rw [mvPolynomialIdentity_7 (wittVector_63 p n S)]
        refine (mvPolynomialIdentity_7 (ev (ResidueGeometry.PrimeFieldClosure p) _ (x ∘ .inl)).toRingHom _ _).trans ?_
        congr 2
        funext l
        exact coeffIdentity_9 hn _ l
      rw [map_sub, map_mul, map_mul, map_pow, denInlGt hn, hq, (hr' none).1, (hdiscInProof_3 _ Sum.inl_injective).2.2.1, map_mul,
        map_mul, map_pow, map_pow, hc, coeffIdentity_9 hn, coeffIdentity_9 hn, mvPolynomialIdentity_354, map_mul, map_mul, aeval_X, mul_pow, ha]
      simp only [Function.comp]
      linear_combination (wittVector_63 p n S (aeval (x ∘ .inl) (mvPolynomialInProof_688 k D bi)) ^ (a + 1) *
        wittVector_63 p n S (x (.inl (.inr (.inl none)))) ^ (a + 1) * wittVector_63 p n S (x (.inl (.inl none))) ^ a) * (hr' none).2
  · have : τ ∘ inlInr_26 σ ν none = fun _ => t₀ := by
      funext o
      cases o with
      | none => exact h₁
      | some w => exact h₂ w
    rw [this]
    exact baseIntermediateFieldMem t₀ (hPowIdentity_361 none)

end HomSuccSubOneTheory

theorem boundCard : PrimeMvPolynomialCondition_39 := fun hT hH _ _ _ φ _ _ _ _ _ n k hn hk =>
  ⟨HomSuccSubOneTheory.bound (Fintype.card φ) n k, fun _ _ D b bi Q₀ R => HomSuccSubOneTheory.inrMemSubmoduleDep hT hH hn hk D b bi Q₀ R⟩

end Arithmetic.WittVectorMethod.IntegerPointTransfer
