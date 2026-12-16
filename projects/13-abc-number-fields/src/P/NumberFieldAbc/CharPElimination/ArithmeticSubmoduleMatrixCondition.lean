import P.AbcPolynomialMethod.WittCoordinatePolynomials.AvoidsCenters
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharPCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PermEmpty

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

def elimInr_11 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : elimInr fun _ : σ => n) : elimInr fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem injectiveElimInr_2 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (elimInr_11 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : elimInr fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : elimInr fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem finsuppIdentity_23 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : ProjectiveVarietiesCondition fun _ : σ => n) :
    asIdealEqP p ω (Finsupp.mapDomain (elimInr_11 n e) a) = asIdealEqP p (ω ∘ e) a := by
  simp only [asIdealEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : elimInr fun _ : ι => n) (c : ℕ) =>
      c • (ω i.1.1 * natDegreeBound p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem bEqFinsupp {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (elimInr fun _ : σ => n) R} {b : ProjectiveVarietiesCondition fun _ : ι => n}
    (hb : b ∈ (rename (elimInr_11 n e) A).support) : ∃ a ∈ A.support, b =
        Finsupp.mapDomain (elimInr_11 n e) a := by
  classical
  rw [support_rename_of_injective (injectiveElimInr_2 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem renameMembership {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatrixCoeffCarrier K n σ}
    (hA : A ∈ submoduleDep p _ K (ω ∘ e) γ) : rename (elimInr_11 n e) A ∈ submoduleDep p _ K ω γ := by
  refine depIffSupport.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := bEqFinsupp he hb
  rw [finsuppIdentity_23]
  exact depIffSupport.1 hA a ha

theorem renameMemDep {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : MatrixCoeffCarrier K n σ}
    (hA : A ∈ submoduleDep_3 p _ K (ω ∘ e) γ) : rename (elimInr_11 n e) A ∈ submoduleDep_3 p _ K ω γ := by
  refine depIffSupport_3.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := bEqFinsupp he hb
  rw [finsuppIdentity_23]
  exact depIffSupport_3.1 hA a ha

omit [Fact p.Prime] in
theorem renameEqAevalIdentity {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (elimInr_11 n e) ((aevalIdentity p (fun _ : σ => n) R s).coeff j) =
        (aevalIdentity p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem mvPolynomialEqAevalIdentity_2 {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((aevalIdentity p (fun _ : σ => n) R s).coeff j) =
        (aevalIdentity p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem pullEqRename (e : σ → ι) : pull p K n e = rename (elimInr_11 n e) := by
  refine algHom_ext fun v => ?_
  have hvImpl : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [aevalIdentity, WittVector.coeff_mk, hvImpl, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem mvPolynomialIdentity_32 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : Pt p ι S) (A : MatrixCoeffCarrier K n σ) :
    ev K _ x (rename (elimInr_11 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem pullEqWittVector {κ : Type} (e : σ → ι) (r : Pt p κ (MatrixCoeffCarrier K n σ)) (F : MatrixCoeffCarrier K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i =>
        WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def renameElimInr_3 (e : σ → ι) : idealMvPowerSeries (MatrixCoeffCarrier K n σ) (fun _ : σ => n) →+* idealMvPowerSeries (MatrixCoeffCarrier K n ι) (fun _ : ι => n) :=
  (rename (R := MatrixCoeffCarrier K n ι) (elimInr_11 n e)).toRingHom.comp
      (MvPolynomial.map (rename (R := K) (elimInr_11 n e)).toRingHom)

theorem renameIdentity_11 (e : σ → ι) (A : MatrixCoeffCarrier K n σ) :
    isRelPrimeBind p _ K (rename (elimInr_11 n e) A) = renameElimInr_3 K e (isRelPrimeBind p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (renameElimInr_3 K e)
      (Pt.map (C : MatrixCoeffCarrier K n σ →+* idealMvPowerSeries (MatrixCoeffCarrier K n σ) (fun _ : σ => n))
      (aevalIdentity p (fun _ : σ => n) K) s) = Pt.map (C : MatrixCoeffCarrier K n ι →+* idealMvPowerSeries (MatrixCoeffCarrier K n ι) (fun _ : ι => n))
      (aevalIdentity p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [Pt.map, WittVector.map_coeff, renameElimInr_3, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, renameEqAevalIdentity]
  have h₂ : ∀ s : σ, WittVector.map (renameElimInr_3 K e) (aevalIdentity p (fun _ : σ => n) (MatrixCoeffCarrier K n σ) s) =
      aevalIdentity p (fun _ : ι => n) (MatrixCoeffCarrier K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, renameElimInr_3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
    rw [mvPolynomialEqAevalIdentity_2, renameEqAevalIdentity]
  have key : (isRelPrimeBind p (fun _ : ι => n) K).toRingHom.comp (rename (elimInr_11 n e)).toRingHom =
      (renameElimInr_3 K e).comp (isRelPrimeBind p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [renameElimInr_3, isRelPrimeBind, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, isRelPrimeBind, ev,
          aeval_X]
      rw [← WittVector.map_coeff (renameElimInr_3 K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem pullEqFinsupp {e : σ → ι} (he : Function.Injective e) (I : ProjectiveVarietiesCondition fun _ : σ => n) (A : MatrixCoeffCarrier K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (elimInr_11 n e) I) (pull p K n e A) := by
  rw [pullEqRename]
  show rename (elimInr_11 n e) ((isRelPrimeBind p _ K A).coeff I) = (isRelPrimeBind p _ K (rename (elimInr_11 n e) A)).coeff _
  rw [renameIdentity_11]
  simp only [renameElimInr_3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (injectiveElimInr_2 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem pullEqGrpOver [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h) := by
  rw [pullEqRename]
  have key : (rename (elimInr_11 n e)).comp (grpOver p (fun _ : σ => n) K) =
      (grpOver p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, grpOver, aeval_X, rename_X, map_pow, renameEqAevalIdentity]
  exact DFunLike.congr_fun key h

theorem arithmeticBound_7 {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : Pt p κ (MatrixCoeffCarrier K n σ))
    (r' : Pt p κ' (MatrixCoeffCarrier K n ι)) (k : ℕ) (heImpl : Function.Injective e')
    (hr : ∀ i, Arithmetic.WittVectorMethod.Core.rowInProof n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (Arithmetic.submoduleInProof_15 p K n k r).map (pull p K n e).toLinearMap ≤ Arithmetic.submoduleInProof_15 p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (elimInr_11 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact renameMemDep p K heImpl 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact renameMembership p K heImpl 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [mvPolynomialIdentity_32, pullEqWittVector]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end Arithmetic.WittVectorMethod.CharPElimination

theorem Arithmetic.WittVectorMethod.CharPElimination.primeCharP_2 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.WittVectorMethod.RationalPointInProof.InjectiveSubmoduleDepCondition p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (elimInr_11 n e) I, ?_, fun A =>
      pullEqFinsupp p K he I A⟩,
    fun S _ _ x A => by rw [pullEqRename]; exact mvPolynomialIdentity_32 p K e x A, fun h => pullEqGrpOver p K e h,
    fun e' r r' k heImpl hr => arithmeticBound_7 p K e e' r r' k heImpl hr⟩
  · rw [pullEqRename]
    exact renameMembership p K he τ γ hA
  · rw [finsuppIdentity_23, Pi.one_comp]

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

def depInProof_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : ProjectiveVarietiesCondition dep) : ℕ :=
  Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) I

def depInProof_30 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (ProjectiveVarietiesCondition dep) :=
  (depBound_4 (p := p) (dep := dep) b).toFinset

def depInProof_20 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (ProjectiveVarietiesCondition dep) :=
  (depInProof_30 p dep t).filter fun I => asIdealEqP p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def supportCoeff_11 {ζ : Type} (k : ℕ) (R : MatrixCoeffCarrier K n ζ) : MatrixCoeffCarrier K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aevalIdentity p (fun _ : Option ζ => n) K none).coeff
      0 ^ (n * (p ^ (n - 1) * k - depInProof_2 p a)) *
    ev K _ (fun w => aevalIdentity p (fun _ : Option ζ => n) K (some w) * wittVector_15 n
        (aevalIdentity p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

end

end Arithmetic.WittVectorMethod.CharPElimination

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def submoduleInProof_57 {ι κ : Type} (w : ℝ) (r : Pt p κ (MatrixCoeffCarrier K n ι)) : Submodule K (MatrixCoeffCarrier K n ι) :=
  (submoduleDep_2 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def wittVector_30 : WittVector p (MatrixCoeffCarrier K n (α ⊕ β)) := mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) den

def mvPolynomialInProof_89 : Pt p (α ⊕ β) (MatrixCoeffCarrier K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittVector_15 n (wittVector_30 p K n den)

def posBound [Finite α] [Finite β] (t : ℕ) : MatrixCoeffCarrier K n (α ⊕ β) →ₗ[K] MatrixCoeffCarrier K n (α ⊕ β) :=
  ∑ I ∈ depInProof_20 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittVector_30 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - depInProof_2 p I)) *
      ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end Arithmetic.WittVectorMethod.CharPElimination

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

def PrimeCharPCondition_48 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S),
  rowInProof n (D * wittVector_15 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def PrimeCharPCondition_51 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (MatrixCoeffCarrier K n ι)),
  (∀ j < n, D.coeff j ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittVector_15 n D).coeff j ∈ submoduleDep p _ K ω
      (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittVector_15 n D).coeff j ∈ submoduleDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def PrimeCharPCondition_16 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ)
  (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      ∀ j < n,
    (wittVector_30 p K n (β := β) den).coeff j ∈ submoduleDep p _ K τ
        (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ submoduleDep p _ K τ
        (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def PrimeCharPCondition_77 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι κ : Type) (r : Pt p κ (MatrixCoeffCarrier K n ι)) (i : κ)
  (Z : WittVector p (MatrixCoeffCarrier K n ι)) (ω : ι → ℝ) (γ : ℝ),
      (∀ j < n, Z.coeff j ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ submoduleInProof_57 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * submoduleDep p _ K ω
      (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def PrimeCharPCondition_196 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (mvPolynomialInProof_89 p K n den num (.inr l)).coeff j ∈
      submoduleInProof_57 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * submoduleDep p _ K 1
          (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def ArithmeticSubmoduleMatrixCondition_20 : Prop := PrimeCharPCondition_51 → PrimeCharPCondition_16 → PrimeCharPCondition_77 → PrimeCharPCondition_196

def PrimeCharPCondition_191 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ)
  (A : MatrixCoeffCarrier K n (α ⊕ β)),
  0 < n → aevalIdentityInl p K n (β := β) den ≠ 0 → A ∈ submoduleDep p _ K 1 b → EvalCondition p K n den num A →
  ∑ I ∈ depInProof_30 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittVector_30 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - depInProof_2 p I)) * ev K _ (mvPolynomialInProof_89 p K n den num)
        (monomial I 1)) = 0

def ArithmeticSubmoduleMatrixCondition_10 : Prop := PrimeCharPCondition_48 → PrimeCharPCondition_191

def PrimeCharPCondition_79 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ)
  (N : MatrixCoeffCarrier K n α) (A : MatrixCoeffCarrier K n (α ⊕ β)),
  posBound p K n den num t (pull p K n .inl N * A) =
      pull p K n .inl N * posBound p K n den num t A

def PrimeCharPCondition_84 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ),
      0 < n → 0 < t →
  posBound p K n den num t 1 = aevalIdentityInl p K n (β := β) den ^ (n * t)

def PrimeCharPCondition_129 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : MatrixCoeffCarrier K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      A ∈ submoduleDep p _ K τ γ →
    posBound p K n den num t A ∈ submoduleDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def ArithmeticSubmoduleMatrixCondition_6 : Prop := PrimeCharPCondition_51 → PrimeCharPCondition_16 → PrimeCharPCondition_129

def PrimeCharPCondition_166 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → aevalIdentityInl p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : MatrixCoeffCarrier K n (α ⊕ β)), t ≤ b → A ∈ submoduleDep p _ K 1 b → EvalCondition p K n den num A →
    aevalIdentityInl p K n (β := β) den ^ (n * (b - t)) * posBound p K n den num t A ∈
      maximalIdealIdentity p K n t b (rel p K n den num) * submoduleDep p _ K 1 (b + n * c * b : ℕ)

def ArithmeticSubmoduleMatrixCondition_13 : Prop := PrimeCharPCondition_191 → PrimeCharPCondition_196 → PrimeCharPCondition_16 → PrimeCharPCondition_166

end Arithmetic.WittVectorMethod.CharPElimination

end

end

section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

theorem primeCharP_10 (hE : PrimeCharPCondition_48) (hD : PrimeCharPCondition_51) (hR : PrimeCharPCondition_16)
    (hW : PrimeCharPCondition_77)
    (hC : ArithmeticSubmoduleMatrixCondition_20) (hT : ArithmeticSubmoduleMatrixCondition_10) (hP : PrimeCharPCondition_79) (h1 : PrimeCharPCondition_84)
    (hRD : ArithmeticSubmoduleMatrixCondition_6) (hRT : ArithmeticSubmoduleMatrixCondition_13) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), CharZeroIsAlgClosedCondition_16 p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum hEqInProof_34
  exact ⟨posBound p K n den num t, fun N A => hP p K n α β den num t N A,
      h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => hRD hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum hEqInProof_34 b A
        hb hA hV⟩

theorem denNum
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), CharZeroIsAlgClosedCondition_16 p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), MvPolynomialWittVectorCondition p K n)
    (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), MvPolynomialWittVectorCondition_2 p K n)
    (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), InjectiveSubmoduleDepCondition p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), AvoidsCenters p K n) : BallEtaleSizedIteratesData :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n,
      hC p K n⟩

end Arithmetic.WittVectorMethod.CharPElimination

end

end

section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.Core

theorem denNum_5 : ArithmeticSubmoduleMatrixCondition_20 := by
  intro hInv arithmeticAllDegreesForm hIso p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (wittVector_30 p K n (β := β) den).coeff j ∈
      submoduleDep p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (arithmeticAllDegreesForm p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have hZImpl := fun j hj => (hInv p K n (α ⊕ β) 1 c (wittVector_30 p K n (β := β) den) hD j hj).2
  exact hIso p K n (α ⊕ β) β (rel p K n den num) l (-wittVector_15 n (wittVector_30 p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) hZImpl j hj

end Arithmetic.WittVectorMethod.CharPElimination

end

end
