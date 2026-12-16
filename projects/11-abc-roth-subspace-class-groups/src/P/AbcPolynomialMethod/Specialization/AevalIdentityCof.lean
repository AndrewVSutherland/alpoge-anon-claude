import P.AbcPolynomialMethod.Specialization.ExistsPrimeCharP
import P.AbcPolynomialMethod.Specialization.GrpOverInr
import P.AbcPolynomialMethod.Specialization.LogPosDivNonneg
import P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep
import P.AbcPolynomialMethod.Specialization.PrimeCharP
import P.AbcPolynomialMethod.Specialization.GrpOverMemSubmoduleDep

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open SharpInequalityReduction (ExplicitBoundsCarrier_2 mvPolynomialWittVector preimageImpl aevalIdentityInl_4 InlDenCondition)

section BGtPrimePrimeSetoidData

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

private def bottomImpl {ι : Type} (hn : 0 < n) (l : ι) : elimInr fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
private theorem aevalIdentityEqBottom {ι : Type} (hn : 0 < n) (l : ι) :
    (aevalIdentity p (fun _ : ι => n) K l).coeff 0 = X (bottomImpl hn l) := by
  simp [aevalIdentity, hn, bottomImpl]

omit [Fact p.Prime] in
private theorem aevalIdentityEqCoeff_3 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (x : Pt p ι S) (l : ι) : ev K _ x ((aevalIdentity p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [aevalIdentityEqBottom hn]
  exact depEqCoeff (K := K) x _

theorem coeffIdentity_9 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : Pt p ι S) (l : ι) : ev K _ x (grpOverInr p K n l) = wittVector_19 p n S (x l) := by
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

theorem pMemSubmoduleDep {ι : Type} {ω : ι → ℝ} {A : ExplicitBoundsCarrier_2 K n ι} {c t₀ : ℝ}
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ submoduleDep_2 p _ K 1 c) : A ∈ submoduleDep p _ K ω (t₀ * c) := by
  refine SupportMonomialSubsetWeightTheory.qMemDep_2 (ω' := fun _ => t₀) hω le_rfl
    (depIffSupport.2 fun a ha => le_of_eq ?_)
  rw [← depIffSupport_2.1 h a ha]
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem aevalIdentityEqCoeff_2 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n)
    (e : α → ι) (x : Pt p ι S) (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (mvPolynomialWittVector p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (mvPolynomialWittVector p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [mvPolynomialWittVector, WittVector.map_coeff]
    · simp [mvPolynomialWittVector, aevalIdentityEqCoeff_3 hn]
  exact DFunLike.congr_fun h F

theorem derivationIdentity_4 {γ α S : Type} [CommRing S] [Algebra K S]
    (c : γ → WittVector p K) (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    mvPolynomialWittVector p K x (specialize c F) =
      mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (mvPolynomialWittVector p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [mvPolynomialWittVector, mvPolynomialInProof_13]
  exact DFunLike.congr_fun h F

theorem grpOverEqAeval {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n)
    (x : Pt p ι S) (h : MvPolynomial ι K) :
    ev K _ x (grpOver p (fun _ : ι => n) K h) = aeval (fun l => wittVector_19 p n S (x l)) h := by
  have : (ev K _ x).comp (grpOver p (fun _ : ι => n) K) = aeval fun l => wittVector_19 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X]
    exact coeffIdentity_9 hn x l
  exact DFunLike.congr_fun this h

theorem aevalIdentityMemTotalDegree [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      submoduleDep p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (mvPolynomialWittVector p K (fun a => aevalIdentity p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((wittVector_19 p n (ExplicitBoundsCarrier_2 K n α)).comp
          (WittVector.map (algebraMap K (ExplicitBoundsCarrier_2 K n α))))
        (fun a => grpOverInr p K n a) F := by
    rw [← wittVectorEqCoeff_2, mvPolynomialWittVector, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((wittVector_19 p n (ExplicitBoundsCarrier_2 K n α)).comp
      (WittVector.map (algebraMap K (ExplicitBoundsCarrier_2 K n α)))) (F.coeff a) =
        C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [wittVectorEqCoeff_2, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (qMemDep
    (ExplicitBounds.DepFactTheory.prodMemDep _ _ (fun l => (a l : ℝ) * 1)
      fun l _ => powMemDep (submoduleDepMembership_2 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

end BGtPrimePrimeSetoidData

section Homogenize

variable {K : Type} [Field K] {σ : Type}

def aevalIdentity_19 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

private theorem degreeLeE {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ} (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem aevalIdentityIsHomogeneous {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) : (aevalIdentity_19 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degreeLeE he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aevalIdentity_38 {S : Type} [CommRing S] [Algebra K S] {e : ℕ}
    {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S)
    (hx : ∀ l, x (some l) = x none * t l) : aeval x (aevalIdentity_19 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [aevalIdentity_19, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degreeLeE he ha
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
    Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem aevalIdentityNeZero_2 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    (h0 : h ≠ 0) : aevalIdentity_19 e h ≠ 0 := by
  intro H
  have := aevalIdentity_38 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
    (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm

end Homogenize

section System

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem evalConditionDen {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : ExplicitBoundsCarrier_2 K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : Pt p (α ⊕ β) S),
      (mvPolynomialWittVector p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, mvPolynomialWittVector p K (x ∘ Sum.inl) den * x (.inr l) =
        mvPolynomialWittVector p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    InlDenCondition p K n den num A := by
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
    Function.Injective (ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity]

def inlInr_26 {ι ζ φ : Type} (s : Bool) (f : φ) :
    Option ζ → ArithmeticFixedDegreeCarrier ι φ ⊕ ExplicitBoundsCarrier_7 ζ φ
  | none => .inl (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f s)
  | some i => .inr (some (f, s, i))

theorem injectiveInlInr {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (inlInr_26 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [inlInr_26]

variable (p K n) {ι ζ φ : Type} [Fintype φ]

def cexpInProof_3 (j : Fin 4) (s : Bool) (R' : φ → ExplicitBoundsCarrier_2 K n (Option ζ)) :
    ExplicitBoundsCarrier_2 K n (ArithmeticFixedDegreeCarrier ι φ ⊕ ExplicitBoundsCarrier_7 ζ φ) :=
  ∑ f, grpOverInr p K n (.inl (.inr (.inl (f, j)))) * preimageImpl p K n (inlInr_26 s f) (R' f)

def inlInr_32 (R' : φ → ExplicitBoundsCarrier_2 K n (Option ζ)) :
    ExplicitBoundsCarrier_2 K n (ArithmeticFixedDegreeCarrier ι φ ⊕ ExplicitBoundsCarrier_7 ζ φ) :=
  grpOverInr p K n (.inl (.inr (.inr 1))) * cexpInProof_3 p K n 2 true R'

def cexpInr (R' : φ → ExplicitBoundsCarrier_2 K n (Option ζ)) :
    ExplicitBoundsCarrier_2 K n (ArithmeticFixedDegreeCarrier ι φ ⊕ ExplicitBoundsCarrier_7 ζ φ) :=
  cexpInProof_3 p K n 3 false R' + grpOverInr p K n (.inr none) * cexpInProof_3 p K n 2 true R'

def aevalIdentityCof {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ) ℤ) (A' : ExplicitBoundsCarrier_2 K n (Option σ)) :
    ExplicitBoundsCarrier_2 K n (ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ) :=
  (mvPolynomialWittVector p K (fun a => aevalIdentity p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    preimageImpl p K n ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity A'

end System

theorem existsPrimeWittVector {γ σ ν ζ φ : Type} [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (n k e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ) ℤ)
    (num : ExplicitBoundsCarrier_7 ζ φ → MvPolynomial (Option γ ⊕ ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ) ℤ) (hn : 0 < n)
    (hW : 𝒜.W.natDegree = 1) (hP : XIdentityGetCondition 𝒜 (n * k) e den cof num) :
    ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResidueGeometry.PrimeFieldClosure p))
      (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) →
      ∀ (m : ℕ) (Q A : Fin m → ExplicitBoundsCarrier_2 (ResidueGeometry.PrimeFieldClosure p) n σ)
        (R : Fin m → φ → ExplicitBoundsCarrier_2 (ResidueGeometry.PrimeFieldClosure p) n ζ) (h : MvPolynomial σ (ResidueGeometry.PrimeFieldClosure p)),
        h ≠ 0 → h.totalDegree ≤ e → grpOver p _ _ h = ∑ i, A i * Q i →
      (∀ i, A i ∈ submoduleDep p _ _ 1 k ∧
        ∀ f, R i f ∈ submoduleDep p _ _ 1 k ∧ 𝒜.NumberFieldFormConditionCondition p n c f (Q i) (R i f)) →
      ∀ (τ : ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ ⊕ ExplicitBoundsCarrier_7 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
        (∀ f, τ (.inl (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧
          ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
      ∀ k'' ≥ k', SizedFibreCondition p _ n (specialize c' den) (fun l => specialize c' (num l))
        ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e
        k'' := by
  classical
  obtain ⟨naturalInProof_78, carrierInProof_29, -⟩ := arithmeticLeMul (Option γ) (ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + naturalInProof_78, fun p _ c' c hc m Q A R h h0 he hEqInProof_34 supportCoeff_37 τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, hpullImpl, hclear⟩ := denNumHjDep p (ResidueGeometry.PrimeFieldClosure p) n
  choose R' hR' using fun i f => hclear k (R i f) hn ((supportCoeff_37 i).2 f).1
  choose A' hA' using fun i => hclear k (A i) hn (supportCoeff_37 i).1
  have hk : ((n * k + 2 + naturalInProof_78 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ naturalInProof_78 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPullMembership_2 : ∀ i f b, preimageImpl p _ n (inlInr_26 (ι := σ ⊕ ν) b f) (R' i f) ∈
      submoduleDep p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (hpullImpl _ (injectiveInlInr b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (hR' i f).1)
  have hInrMembership : ∀ i j b, cexpInProof_3 p (ResidueGeometry.PrimeFieldClosure p) n (ι := σ ⊕ ν) j b (R' i) ∈
      submoduleDep p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulMemDep (submoduleDepMembership_2 hn _) (hPullMembership_2 i f b)
  have hPullMembership : ∀ i f, preimageImpl p _ n (inlInr_26 (ι := σ ⊕ ν) true f) (R' i f) ∈
      submoduleDep p (fun _ => n) (ResidueGeometry.PrimeFieldClosure p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (hpullImpl _ (injectiveInlInr true f)).1 τ _ _ (pMemSubmoduleDep (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
      (x : Pt p (ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ ⊕ ExplicitBoundsCarrier_7 ζ φ) S),
      (mvPolynomialWittVector p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, mvPolynomialWittVector p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        mvPolynomialWittVector p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (ResidueGeometry.PrimeFieldClosure p) _ x (inlInr_32 p _ n (R' i) -
        grpOverInr p _ n (.inl (.inr (.inr 0))) * cexpInr p _ n (R' i)) = 0) ∧
      ev (ResidueGeometry.PrimeFieldClosure p) _ x (aevalIdentityInl_4 p _ n (β := ExplicitBoundsCarrier_7 ζ φ) (specialize c' den) *
          grpOver p _ _ (rename (fun s => Sum.inl (ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity s)) (aevalIdentity_19 e h)) -
        ∑ i, preimageImpl p _ n Sum.inl (aevalIdentityCof p _ n c' cof (A' i)) * inlInr_32 p _ n (R' i)) =
        0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
    simp only [derivationIdentity_4] at h0 hrel
    set cS : Option γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c' g)
    set cc : γ → WittVector p S :=
      fun g => WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) S) (c g)
    have hden : IsUnit (mvPolynomialInProof_13 cS (x ∘ Sum.inl) den) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨hExistsLeftInv, hSubringIdentity_4⟩ := hN.exists_left_inv
    have hInlIdentity_9 : hExistsLeftInv * x (.inl (.inl none)) = 1 := hSubringIdentity_4
    set t : σ ⊕ ν → WittVector p S := fun l => hExistsLeftInv * x (.inl (.inl (some l)))
    have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by
      simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * hInlIdentity_9
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -mvPolynomialInProof_13 cc t (𝒜.W.coeff 0) with wittVectorDerivation
    have hΘ : evalMvPolynomial cc t Θ 𝒜.W = 0 := by
      rw [evalMvPolynomial, 𝒜.monic.eq_X_add_C hW]
      simp [wittVectorDerivation]
    obtain ⟨hunit, hidImpl, hAevalIdentity_6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
    obtain ⟨-, -, hD, hB, hnuImpl, -, -⟩ := hunit.1 hden
    obtain ⟨hz, hE1⟩ := (hAevalIdentity_6 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz hE1 hidImpl hnuImpl
    obtain ⟨hMvPolynomialSpecialises, hHahnSeriesIdentity_2⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) =
        wittVector_19 p n S (hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.β f)) *
          ev (ResidueGeometry.PrimeFieldClosure p) _
              (fun j => hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((supportCoeff_37 i).2 f).2 S t Θ _ _ (coeffNeZero hD) hΘ
        (fun j => mulEqY hHahnSeriesIdentity_2 _) (mulEqY hHahnSeriesIdentity_2 _)
    have complexInProof_13 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f b)) * (hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.z f j)) :=
            fun f b j => by
      linear_combination hMvPolynomialSpecialises * hz f b j - x (.inr (some (f, b, j))) * hHahnSeriesIdentity_2
    have hValueEqZero_16 : ∀ i f b, ev (ResidueGeometry.PrimeFieldClosure p) _ x (preimageImpl p _ n (inlInr_26 b f) (R' i f)) =
        wittVector_19 p n S (x (.inl (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.z f j)) (R i f) :=
      fun i f b => by
      rw [(hpullImpl _ (injectiveInlInr b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ inlInr_26 b f) _ (coeffNeZero (hnuImpl f b))
        (fun j => complexInProof_13 f b j)
    have hd : wittVector_19 p n S hMvPolynomialSpecialises * wittVector_19 p n S (mvPolynomialInProof_13 cc t 𝒜.D) = 1 := by
      rw [← map_mul, hHahnSeriesIdentity_2, map_one]
    have hcoordEach : ∀ i f b, ev (ResidueGeometry.PrimeFieldClosure p) _ x (preimageImpl p _ n (inlInr_26 b f) (R' i f)) *
        wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) =
          wittVector_19 p n S (x (.inl (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
          wittVector_19 p n S (mvPolynomialInProof_13 cc t 𝒜.D) * ev (ResidueGeometry.PrimeFieldClosure p) _
              (fun l => t (.inl l)) (Q i) :=
      fun i f b => by
      rw [hValueEqZero_16, hQ i f, map_mul]
      linear_combination -(wittVector_19 p n S (x (.inl (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f b))) ^ (n * k) *
        wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun j => hMvPolynomialSpecialises * evalMvPolynomial cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ x (preimageImpl p _ n (inlInr_26 b f) (R' i f))) *
          ∏ f, wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) =
        wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl) (mvPolynomialInProof_13 cc t 𝒜.D)
          (fun f => evalMvPolynomial cc t Θ (𝒜.β f)) j b) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [inrInl_2, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f'))) * hcoordEach i f b
    have hprodImpl : ∏ f, wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (wittVector_19 p n S)).ne_zero
    have hPowBoundEqZero := congrArg (wittVector_19 p n S) hE1
    have hidImpl_2 := congrArg (wittVector_19 p n S) hidImpl
    simp only [map_mul, map_add, map_pow, map_prod] at hPowBoundEqZero hidImpl_2
    have hEquivPerm : ∀ i (j : Fin 4) b,
        ev (ResidueGeometry.PrimeFieldClosure p) _ x (cexpInProof_3 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ x (preimageImpl p _ n (inlInr_26 b f) (R' i f)) :=
              fun i j b => by
      simp only [cexpInProof_3, map_sum, map_mul, coeffIdentity_9 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, inlInr_32, cexpInr, map_mul, map_add, map_mul, hEquivPerm, hEquivPerm,
        coeffIdentity_9 hn, coeffIdentity_9 hn, coeffIdentity_9 hn]
      refine (mul_left_inj' hprodImpl).1 ?_
      rw [zero_mul]
      linear_combination wittVector_19 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        wittVector_19 p n S (x (.inl (.inr (.inr 0)))) * wittVector_19 p n S (x (.inr none)) * hL i 2 true +
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) * hPowBoundEqZero
    ·
      have hSubfieldIdentity_3 : ev (ResidueGeometry.PrimeFieldClosure p) _ x
          (aevalIdentityInl_4 p _ n (β := ExplicitBoundsCarrier_7 ζ φ) (specialize c' den)) =
          wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) den) := by
        rw [aevalIdentityInl_4, map_pow, aevalIdentityEqCoeff_2 hn Sum.inl,
            derivationIdentity_4]
        rfl
      have tendstoInProof_16 := grpOverEqAeval (K := ResidueGeometry.PrimeFieldClosure p) hn (fun l => t (.inl l)) h
      have hSubfieldGt : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ ⊕ ExplicitBoundsCarrier_7 ζ φ => n) x
          (grpOver p _ _ (rename (fun s => Sum.inl (ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity s)) (aevalIdentity_19 e h))) =
          wittVector_19 p n S (x (.inl (.inl none))) ^ e *
            ∑ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
              ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
        rw [grpOverEqAeval hn, aeval_rename, aevalIdentity_38 he _ (fun l => wittVector_19 p n S (t (.inl l)))
          (fun l => by
            change wittVector_19 p n S (x (.inl (.inl (some (.inl l))))) =
              wittVector_19 p n S (x (.inl (.inl none))) * wittVector_19 p n S (t (.inl l))
            rw [ht', map_mul])]
        rw [← tendstoInProof_16, hEqInProof_34, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) _ x
          (preimageImpl p _ n Sum.inl (aevalIdentityCof p _ n c' cof (A' i))) =
          wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) cof) *
            (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(hpullImpl _ Sum.inl_injective).2.2.1, aevalIdentityCof, map_mul, map_pow,
          aevalIdentityEqCoeff_2 hn (fun a => a), (hpullImpl _ injectiveInProof_22).2.2.1,
          derivationIdentity_4, (hA' i).2.2 S ((x ∘ Sum.inl) ∘ ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity)
            (fun l => t (.inl l)) (coeffNeZero hN) (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, hSubfieldIdentity_3, hSubfieldGt, map_sum]
      simp only [map_mul, hAv, inlInr_32, coeffIdentity_9 hn, hEquivPerm]
      refine (mul_left_inj' hprodImpl).1 ?_
      rw [zero_mul]
      have hs : (∑ i, wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) cof) *
            (wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
              ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i)) *
            (wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, wittVector_19 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (ResidueGeometry.PrimeFieldClosure p) _ x (preimageImpl p _ n (inlInr_26 true f) (R' i f)))) *
            ∏ f, wittVector_19 p n S (evalMvPolynomial cc t Θ (𝒜.β f)) =
          wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) cof) * wittVector_19 p n S (x (.inl (.inl none))) ^
            (n * k) * wittVector_19 p n S (x (.inl (.inr (.inr 1)))) *
            wittVector_19 p n S (inrInl_2 (n * k) (x ∘ Sum.inl) (mvPolynomialInProof_13 cc t 𝒜.D)
              (fun f => evalMvPolynomial cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
              ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (wittVector_19 p n S (mvPolynomialInProof_13 cS (x ∘ Sum.inl) cof) *
          wittVector_19 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
          wittVector_19 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (A i) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t (.inl l)) (Q i)) * hidImpl_2 - hs
  refine ⟨m, fun i => inlInr_32 p _ n (R' i), fun i => cexpInr p _ n (R' i),
    fun i => aevalIdentityCof p _ n c' cof (A' i), aevalIdentity_19 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    aevalIdentityNeZero_2 he h0, aevalIdentityIsHomogeneous he,
    evalConditionDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine qMemDep (mulMemDep (submoduleDepMembership hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulMemDep (qMemDep (submoduleDepMembership hn τ _) (hτ f).2.1) (hPullMembership i f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulMemDep (submoduleDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith)
  · exact add_mem (qMemDep (hInrMembership i 3 false) (by linarith))
      (qMemDep (mulMemDep (submoduleDepMembership_2 hn _) (hInrMembership i 2 true)) (by linarith))
  · refine qMemDep (mulMemDep (aevalIdentityMemTotalDegree hn _)
      ((hpullImpl _ injectiveInProof_22).1 1 _ _ (by
        rw [Pi.one_comp]; exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (hA' i).1))) ?_
    have := carrierInProof_29 (WittVector p (ResidueGeometry.PrimeFieldClosure p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ naturalInProof_78 := by exact_mod_cast this
    linarith
  · exact evalConditionDen fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition
