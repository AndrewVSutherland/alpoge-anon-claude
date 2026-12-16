module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AvoidsCenters

@[expose] public section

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

theorem finsuppIdentity_23 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ) (a : ProjectiveVarietiesCondition fun _ : σ => n) :
    asIdealEqP p ω (Finsupp.mapDomain (elimInr_11 n e) a) = asIdealEqP p (ω ∘ e) a := by
  simp only [asIdealEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : elimInr fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * natDegreeBound p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem bEqFinsupp {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (elimInr fun _ : σ => n) R} {b : ProjectiveVarietiesCondition fun _ : ι => n}
    (hb : b ∈ (rename (elimInr_11 n e) A).support) : ∃ a ∈ A.support, b = Finsupp.mapDomain (elimInr_11 n e) a := by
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
    rename (elimInr_11 n e) ((aevalIdentity p (fun _ : σ => n) R s).coeff j) = (aevalIdentity p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem mvPolynomialEqAevalIdentity_2 {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((aevalIdentity p (fun _ : σ => n) R s).coeff j) = (aevalIdentity p (fun _ : σ => n) R' s).coeff j := by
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
    pull p K n e (ev K _ r F) = ev K _ (fun i => WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def renameElimInr_3 (e : σ → ι) : idealMvPowerSeries (MatrixCoeffCarrier K n σ) (fun _ : σ => n) →+* idealMvPowerSeries (MatrixCoeffCarrier K n ι) (fun _ : ι => n) :=
  (rename (R := MatrixCoeffCarrier K n ι) (elimInr_11 n e)).toRingHom.comp (MvPolynomial.map (rename (R := K) (elimInr_11 n e)).toRingHom)

theorem renameIdentity_11 (e : σ → ι) (A : MatrixCoeffCarrier K n σ) :
    isRelPrimeBind p _ K (rename (elimInr_11 n e) A) = renameElimInr_3 K e (isRelPrimeBind p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (renameElimInr_3 K e) (Pt.map (C : MatrixCoeffCarrier K n σ →+* idealMvPowerSeries (MatrixCoeffCarrier K n σ) (fun _ : σ => n))
      (aevalIdentity p (fun _ : σ => n) K) s) = Pt.map (C : MatrixCoeffCarrier K n ι →+* idealMvPowerSeries (MatrixCoeffCarrier K n ι) (fun _ : ι => n))
      (aevalIdentity p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [Pt.map, WittVector.map_coeff, renameElimInr_3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, renameEqAevalIdentity]
  have h₂ : ∀ s : σ, WittVector.map (renameElimInr_3 K e) (aevalIdentity p (fun _ : σ => n) (MatrixCoeffCarrier K n σ) s) =
      aevalIdentity p (fun _ : ι => n) (MatrixCoeffCarrier K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, renameElimInr_3, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [mvPolynomialEqAevalIdentity_2, renameEqAevalIdentity]
  have key : (isRelPrimeBind p (fun _ : ι => n) K).toRingHom.comp (rename (elimInr_11 n e)).toRingHom =
      (renameElimInr_3 K e).comp (isRelPrimeBind p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [renameElimInr_3, isRelPrimeBind, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, isRelPrimeBind, ev, aeval_X]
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
  have key : (rename (elimInr_11 n e)).comp (grpOver p (fun _ : σ => n) K) = (grpOver p (fun _ : ι => n) K).comp (rename e) := by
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
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (elimInr_11 n e) I, ?_, fun A => pullEqFinsupp p K he I A⟩,
    fun S _ _ x A => by rw [pullEqRename]; exact mvPolynomialIdentity_32 p K e x A, fun h => pullEqGrpOver p K e h,
    fun e' r r' k heImpl hr => arithmeticBound_7 p K e e' r r' k heImpl hr⟩
  · rw [pullEqRename]
    exact renameMembership p K he τ γ hA
  · rw [finsuppIdentity_23, Pi.one_comp]
