import P.AbcPolynomialMethod.WittCoordinatePolynomials.AevalConditionIsUnitCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.AvoidsCenters
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep

section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def SubmoduleDenCondition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (MatrixCoeffCarrier K n (α ⊕ β)), 𝒳 ≤ submoduleDep p _ K 1 k ∧ 𝒳 ≤ submoduleDep p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ submoduleDep p (fun _ : α ⊕ β => n) K 1 k,
        aevalIdentityInl p K n den ^ E * (Q - aevalIdentityInl_2 p K n u ^ a * B) ∈
      submoduleInProof_15 p K n k (rel p K n den num) * submoduleDep p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      aevalIdentityInl p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ submoduleInProof_15 p K n k (rel p K n den num)) * submoduleDep p _ K 1 k

def MvPolynomialDenCondition (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → MatrixCoeffCarrier K n (α ⊕ β)) (A : Fin m → MatrixCoeffCarrier K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ submoduleDep p _ K τ γ ∧ P i ∈ submoduleDep p _ K 1 k ∧ R i ∈ submoduleDep p _ K 1 k ∧ A i ∈ submoduleDep p _ K 1 k ∧
      EvalCondition p K n den num (P i - aevalIdentityInl_2 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    EvalCondition p K n den num (aevalIdentityInl p K n den * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

structure NumberFieldDenMvPolynomialCofData {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : logDiscr F ≤ ρ * J
  small : ∀ g, varLocalHeight (c g) ≤ ρ * J
  size : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  denNeZero : derivationInProof_2 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, derivationInProof_2 c (z ∘ .inl) den * z (.inr l) = derivationInProof_2 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ intLogHeight M ≤ k * J

def MvPolynomialIsHomogeneousCondition_5 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, varLocalHeight (H.coeff a) ≤ r) ∧ eval y H = 0

def BirationalData : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        a * intLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
      aevalIdentityInl p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      SubmoduleDenCondition p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    MvPolynomialIsHomogeneousCondition_5 κ (r * J) fun i => z (.inl (e i))

def NumberFieldLogCondition_2 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ varLocalHeight (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def NumberFieldMaxCondition : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F ∧ ∀ x y : 𝓞 F,
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧ ht (x : F) ≤ varLocalHeight x ∧
  intLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x ∧
  (x ≠ 0 → intLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ,
      varLocalHeight (n : 𝓞 F) = intLogHeight n

abbrev ArithmeticCarrier_2 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def mvPolynomialInProof_28 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (ArithmeticCarrier_2 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev LeadInlCarrier (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev InrInlCarrier (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def LeadInlCarrier.polynomialMvPolynomial_5 {ι φ : Type} (f : φ) (s : Bool) : LeadInlCarrier ι φ :=
  .inr (.inl (f, if s then 1 else 0))
def LeadInlCarrier.isOfFinOrderEqValuationIdentity {σ ν φ : Type} (o : Option σ) : LeadInlCarrier (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def inrInl_2 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : LeadInlCarrier ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (LeadInlCarrier.polynomialMvPolynomial_5 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def XIdentityGetCondition {γ ι ζ φ : Type} [Fintype φ] (𝒜 : UniformlyEncardCondition γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (num : InrInlCarrier ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R),
    (IsUnit (derivationInProof_2 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalDerivation c t Θ 𝒜.W = 0 →
      let D := derivationInProof_2 c t 𝒜.D
      let β := fun f => evalDerivation c t Θ (𝒜.β f)
      (IsUnit (derivationInProof_2 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
          (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (LeadInlCarrier.polynomialMvPolynomial_5 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (inrInl_2 A x D β 2 true)) ∧
      derivationInProof_2 c' x den * x (.inl none) ^ e * ∏ f, β f =
        derivationInProof_2 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * inrInl_2 A x D β 2 true ∧
      (IsUnit (derivationInProof_2 c' x den) → ∀ w : InrInlCarrier ζ φ → R,
          (∀ l, derivationInProof_2 c' x den * w l = derivationInProof_2 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (LeadInlCarrier.polynomialMvPolynomial_5 f s) * evalDerivation c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * inrInl_2 A x D β 2 true =
          x (.inr (.inr 0)) * (inrInl_2 A x D β 3 false + w none * inrInl_2 A x D β 2 true))

end Arithmetic.V.DegreeOneTransfer

end

end

section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.DenCofCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V

variable {p : ℕ} [Fact p.Prime]

def wittVector_19 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem wittVectorEqCoeff_2 {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    wittVector_19 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def grpOverInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatrixCoeffCarrier K n ι :=
  (aevalIdentity p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def bottomImpl {ι : Type} (hn : 0 < n) (l : ι) : elimInr fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem aevalIdentityEqBottom {ι : Type} (hn : 0 < n) (l : ι) :
    (aevalIdentity p (fun _ : ι => n) K l).coeff 0 = X (bottomImpl hn l) := by
  simp [aevalIdentity, hn, bottomImpl]

omit [Fact p.Prime] in
theorem aevalIdentityEqCoeff_3 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : Pt p ι S)
    (l : ι) :
    ev K _ x ((aevalIdentity p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [aevalIdentityEqBottom hn]
  exact depEqCoeff (K := K) x _

theorem coeffIdentity_9 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (l : ι) :
    ev K _ x (grpOverInr p K n l) = wittVector_19 p n S (x l) := by
  rw [grpOverInr, map_pow, aevalIdentityEqCoeff_3 hn, wittVectorEqCoeff_2]

theorem submoduleDepMembership {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    grpOverInr p K n l ∈ submoduleDep p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [grpOverInr, aevalIdentityEqBottom hn, X_pow_eq_monomial]
  refine depIffSupport.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [natDegreeBound, bottomImpl, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem submoduleDepMembership_2 {ι : Type} (hn : 0 < n) (l : ι) :
    grpOverInr p K n l ∈ submoduleDep p (fun _ : ι => n) K 1 1 :=
  submoduleDepMembership hn 1 l

theorem qMemDep {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : MatrixCoeffCarrier K n ι} (h : A ∈ submoduleDep p _ K ω a)
    (hab : a ≤ b) :
    A ∈ submoduleDep p _ K ω b :=
  depIffSupport.2 fun c hc => (depIffSupport.1 h c hc).trans hab

theorem pMemSubmoduleDep {ι : Type} {ω : ι → ℝ} {A : MatrixCoeffCarrier K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ submoduleDep_2 p _ K 1 c) : A ∈ submoduleDep p _ K ω (t₀ * c) := by
  refine SupportMonomialSubsetWeightTheory.qMemDep_2 (ω' := fun _ => t₀) hω le_rfl (depIffSupport.2 fun a ha => le_of_eq ?_)
  rw [← depIffSupport_2.1 h a ha]
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem prodMemDep {ι α : Type} (s : Finset α) (A : α → MatrixCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ submoduleDep p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ submoduleDep p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powMemDep (Submodule.zero_mem (submoduleDep p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulMemDep (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem aevalIdentityEqCoeff_2 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι)
    (x : Pt p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (mvPolynomialWittVector p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (mvPolynomialWittVector p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [mvPolynomialWittVector, WittVector.map_coeff]
    · simp [mvPolynomialWittVector, aevalIdentityEqCoeff_3 hn]
  exact DFunLike.congr_fun h F

theorem derivationIdentity_4 {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    mvPolynomialWittVector p K x (specialize c F) = derivationInProof_2
        (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (mvPolynomialWittVector p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      derivationInProof_2 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [mvPolynomialWittVector, derivationInProof_2]
  exact DFunLike.congr_fun h F

theorem grpOverEqAeval {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (h : MvPolynomial ι K) : ev K _ x (grpOver p (fun _ : ι => n) K h) =
        aeval (fun l => wittVector_19 p n S (x l)) h := by
  have : (ev K _ x).comp (grpOver p (fun _ : ι => n) K) = aeval fun l => wittVector_19 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X]
    show ev K _ x (grpOverInr p K n l) = _
    exact coeffIdentity_9 hn x l
  exact DFunLike.congr_fun this h

theorem aevalIdentityMemTotalDegree [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      submoduleDep p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((wittVector_19 p n (MatrixCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatrixCoeffCarrier K n α))))
        (fun a => grpOverInr p K n a) F := by
    rw [← wittVectorEqCoeff_2, mvPolynomialWittVector, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((wittVector_19 p n (MatrixCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatrixCoeffCarrier K n α))))
      (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [wittVectorEqCoeff_2, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => powMemDep (submoduleDepMembership_2 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def aevalIdentity_19 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem degreeLeE {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem aevalIdentityIsHomogeneous {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (aevalIdentity_19 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degreeLeE he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aevalIdentity_38 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (aevalIdentity_19 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [aevalIdentity_19, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degreeLeE he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
        Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem aevalIdentityNeZero_2 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    aevalIdentity_19 e h ≠ 0 := by
  intro H
  have := aevalIdentity_38 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
      (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem evalConditionDen {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : MatrixCoeffCarrier K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : Pt p (α ⊕ β) S),
      (mvPolynomialWittVector p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, mvPolynomialWittVector p K (x ∘ Sum.inl) den * x (.inr l) = mvPolynomialWittVector p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    EvalCondition p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hmapImpl : ∀ F, mvPolynomialWittVector p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (mvPolynomialWittVector p K (x ∘ Sum.inl) F) := by
    intro F
    have : mvPolynomialWittVector p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (mvPolynomialWittVector p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [mvPolynomialWittVector, WittVector.map_coeff]
      · simp [mvPolynomialWittVector, Pt.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (Pt.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hmapImpl, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hmapImpl, hmapImpl, ← hrel l, map_mul]; rfl)
  rw [← subfieldIdentity] at key
  exact hj (by rw [key, map_zero])

theorem mulEqY {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeffNeZero {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem injectiveInProof_22 {σ ν φ : Type} :
    Function.Injective (LeadInlCarrier.isOfFinOrderEqValuationIdentity (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [LeadInlCarrier.isOfFinOrderEqValuationIdentity]

def inlInr_26 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ
  | none => .inl (LeadInlCarrier.polynomialMvPolynomial_5 f s)
  | some i => .inr (some (f, s, i))

theorem injectiveInlInr {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (inlInr_26 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [inlInr_26]

section SubgroupCoreConditionCondition
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def cexpInProof_3 (j : Fin 4) (s : Bool) (R' : φ → MatrixCoeffCarrier K n (Option ζ)) :
    MatrixCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  ∑ f, grpOverInr p K n (.inl (.inr (.inl (f, j)))) * pull p K n (inlInr_26 s f) (R' f)

def inlInr_32 (R' : φ → MatrixCoeffCarrier K n (Option ζ)) : MatrixCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  grpOverInr p K n (.inl (.inr (.inr 1))) * cexpInProof_3 p K n 2 true R'

def cexpInr (R' : φ → MatrixCoeffCarrier K n (Option ζ)) : MatrixCoeffCarrier K n (LeadInlCarrier ι φ ⊕ InrInlCarrier ζ φ) :=
  cexpInProof_3 p K n 3 false R' + grpOverInr p K n (.inr none) * cexpInProof_3 p K n 2 true R'

def aevalIdentityCof {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ)
    (A' : MatrixCoeffCarrier K n (Option σ)) : MatrixCoeffCarrier K n (LeadInlCarrier (σ ⊕ ν) φ) :=
  (mvPolynomialWittVector p K (fun a => aevalIdentity p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n LeadInlCarrier.isOfFinOrderEqValuationIdentity A'
end SubgroupCoreConditionCondition

end Arithmetic.V.DegreeOneTransfer.DenCofCondition

namespace Arithmetic.V.DegreeOneTransfer
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V DenCofCondition

end Arithmetic.V.DegreeOneTransfer

end

end

section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer
open MvPolynomial

namespace AlgebraicNumbersPlaceCondition_4

theorem derivationEqElim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    derivationInProof_2 c x (X v) = Sum.elim c x v := by
  simp [derivationInProof_2]

theorem derivationIdentity_10 {γ ι ζ φ : Type} (𝒜 : UniformlyEncardCondition γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : evalDerivation c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c t Θ q = derivationInProof_2 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = derivationInProof_2 c t (-𝒜.W.coeff 0) := by
    rw [evalDerivation, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, evalDerivation, Polynomial.eval₂_at_apply]

theorem mulIff_6 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u)
    (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem mulIffAdd {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mulIff_6 hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end AlgebraicNumbersPlaceCondition_4

end Arithmetic.V.DegreeOneTransfer

end

end
