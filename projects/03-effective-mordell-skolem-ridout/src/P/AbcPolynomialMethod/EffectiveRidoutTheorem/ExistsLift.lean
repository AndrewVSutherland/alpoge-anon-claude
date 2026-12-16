module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.PrimeMvPolynomialCondition
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.WittStructureIntIsWeightedHomogeneous

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def subfieldInProof_106 (n : ℕ) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n) :=
  rename fun v => (⟨(some (Fin.castSucc v.1.1), v.1.2), v.2⟩ : elimInr (fun _ : Option (Fin 3) => n))

def wittVectorSubfield_13 (n : ℕ) : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n)) :=
  aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) (some 2) - aevalIdentity p _ (ResidueGeometry.PrimeFieldClosure p) none

def inlInProof_51 (R d : ℕ) : ArithmeticRothCarrier R → ℕ := fun l => if l = Sum.inl 2 then d else 1

def arithmeticRoth_124 : Option (Fin 3) → ℕ := fun l => if l = some 2 ∨ l = none then 1 else 0

theorem aevalIdentityEqElimInr_5 {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ} (h : j < dep l) :
    (aevalIdentity p dep K l).coeff j = X (⟨(l, j), h⟩ : elimInr dep) := by
  rw [aevalIdentity, WittVector.coeff_mk, dif_pos h]
  rfl

theorem aevalIdentityEqZero_19 {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ}
    (h : ¬ j < dep l) : (aevalIdentity p dep K l).coeff j = 0 := by
  simp [aevalIdentity, h]

theorem depMembership_12 {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] (ω : ι → ℝ) (v : elimInr dep) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K ω (ω v.1.1 * natDegreeBound p v) := by
  rw [depIffSupport_2]
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem monomialMemSubmoduleDep_7 {ι ι' : Type} {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} {K : Type} [Field K]
    (φ : idealMvPowerSeries K dep →ₐ[K] idealMvPowerSeries K naturalInProof_37) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : elimInr dep, φ (X v) ∈ submoduleDep_2 p naturalInProof_37 K ω' (ω v.1.1 * natDegreeBound p v)) (a : ProjectiveVarietiesCondition dep) (c : K) :
    φ (monomial a c) ∈ submoduleDep_2 p naturalInProof_37 K ω' (asIdealEqP p ω a) := by
  classical
  have hC : φ (C c) ∈ submoduleDep_2 p naturalInProof_37 K ω' 0 := by
    have e : φ (C c) = C c := by simpa [algebraMap_eq] using φ.commutes c
    rw [e, depIffSupport_2]
    intro b hb
    rw [mem_support_iff, coeff_C] at hb
    split_ifs at hb with h0
    · subst h0
      simp [asIdealEqP]
    · exact absurd rfl hb
  have h1 : (1 : idealMvPowerSeries K naturalInProof_37) ∈ submoduleDep_2 p naturalInProof_37 K ω' 0 := by
    simpa using powMemDep_2 (Submodule.zero_mem _ : (0 : idealMvPowerSeries K naturalInProof_37) ∈ submoduleDep_2 p naturalInProof_37 K ω' 0) 0
  have key : ∀ s : Finset (elimInr dep), (∏ v ∈ s, φ (X v ^ a v)) ∈
      submoduleDep_2 p naturalInProof_37 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h1
    · intro v s hvImpl ih
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
      exact mulMemDep_3 (by rw [map_pow]; exact powMemDep_2 (h v) _) ih
  have hdegImpl : asIdealEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
    simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, hdegImpl, ← zero_add (∑ v ∈ a.support, _)]
  exact mulMemDep_3 hC (key _)

theorem submoduleDepMembership_24 {ι ι' : Type} {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} {K : Type} [Field K]
    (φ : idealMvPowerSeries K dep →ₐ[K] idealMvPowerSeries K naturalInProof_37) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : elimInr dep, φ (X v) ∈ submoduleDep_2 p naturalInProof_37 K ω' (ω v.1.1 * natDegreeBound p v)) {Q : idealMvPowerSeries K dep} {γ : ℝ}
    (hQ : Q ∈ submoduleDep_2 p dep K ω γ) : φ Q ∈ submoduleDep_2 p naturalInProof_37 K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← depIffSupport_2.1 hQ a ha]
  exact monomialMemSubmoduleDep_7 p φ h a _

end


section
variable (p : ℕ) [Fact p.Prime]

theorem renameEqAeval_6 {σ τ : Type} (f : σ → τ) (G : MvPolynomial σ ℤ) :
    rename f G = aeval (fun i => (X (f i) : MvPolynomial τ ℤ)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

theorem isWeightedHomogeneousInl (R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d) :
    IsWeightedHomogeneous (inlInProof_51 R d) (mvPolynomialInProof_121 F R (Sum.inl 0)) d := by
  simp only [mvPolynomialInProof_121, Sum.elim_inl, Matrix.cons_val_zero]
  refine IsWeightedHomogeneous.sub ?_ ?_
  · simpa [inlInProof_51] using isWeightedHomogeneous_X ℤ (inlInProof_51 R d) (Sum.inl 2 : ArithmeticRothCarrier R)
  · rw [renameEqAeval_6]
    refine StructureWittPolynomialEqSumCMulTheory.polynomialAeval hF fun i => ?_
    have hi : inlCastSucc R i ≠ Sum.inl 2 := by fin_cases i <;> simp [inlCastSucc, Fin.ext_iff]
    simpa [inlInProof_51, hi] using isWeightedHomogeneous_X ℤ (inlInProof_51 R d) (inlCastSucc R i)

theorem submoduleDepMembership_21 (n R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d)
    (v : elimInr (fun _ : Option (Fin 3) => n)) :
    subfieldInProof_50 p n R F (X v) ∈ submoduleDep_2 p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (fun l => (inlInProof_51 R d l : ℝ))
      (arithmeticRoth_45 d v.1.1 * natDegreeBound p v) := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  cases l with
  | none =>
    have h := submoduleDepMemRestrictSupportIff p (ArithmeticRothCarrier R) (inlInProof_51 R d) n d j (mvPolynomialInProof_121 F R (Sum.inl 0))
      (isWeightedHomogeneousInl R d F hF) hj
    have e : arithmeticRoth_45 d (none : Option (Fin 3)) * natDegreeBound p (dep := fun _ : Option (Fin 3) => n) ⟨(none, j), hj⟩ =
        (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
      simp only [arithmeticRoth_45, natDegreeBound]
      simp
      ring
    have hx : subfieldInProof_50 p n R F (X ⟨(none, j), hj⟩) = (subfieldInProof_19 p n R F (Sum.inl 0)).coeff j := by
      exact aeval_X _ _
    rw [e, hx]
    exact h
  | some i =>
    have e : arithmeticRoth_45 d (some i) * natDegreeBound p (dep := fun _ : Option (Fin 3) => n) ⟨(some i, j), hj⟩ =
        (inlInProof_51 R d (inlCastSucc_2 R i) : ℝ) *
          natDegreeBound p (dep := fun _ : ArithmeticRothCarrier R => n) ⟨(inlCastSucc_2 R i, j), hj⟩ := by
      have hw : arithmeticRoth_45 d (some i) = (inlInProof_51 R d (inlCastSucc_2 R i) : ℝ) := by
        fin_cases i <;> simp [arithmeticRoth_45, inlInProof_51, inlCastSucc_2, Fin.ext_iff]
      rw [hw]
      rfl
    have hx : subfieldInProof_50 p n R F (X ⟨(some i, j), hj⟩) =
        X (R := ResidueGeometry.PrimeFieldClosure p) (σ := elimInr (fun _ : ArithmeticRothCarrier R => n)) ⟨(inlCastSucc_2 R i, j), hj⟩ := by
      exact aeval_X _ _
    rw [e, hx]
    exact depMembership_12 p (K := ResidueGeometry.PrimeFieldClosure p) (fun l => (inlInProof_51 R d l : ℝ))
      (dep := fun _ : ArithmeticRothCarrier R => n) ⟨(inlCastSucc_2 R i, j), hj⟩

theorem subfieldIdentity_40 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    (subfieldInProof_50 p n R F).comp (subfieldInProof_106 p n) = subfieldInProof_27 p n R := by
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply]
  erw [rename_X, rename_X, aeval_X] <;> rfl

theorem wittVectorEqAeval_4 {σ S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (x : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval (fun i => WittVector.map g (x i)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all

end

section
variable (p : ℕ) [Fact p.Prime]

theorem wittVectorEqAevalIdentity_8 (n R : ℕ) (i : Fin 2) :
    WittVector.map (subfieldInProof_27 p n R).toRingHom (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) i) =
      aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (inlCastSucc R i) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [aevalIdentityEqElimInr_5 p (arithmeticRoth_2 n) _ i h, aevalIdentityEqElimInr_5 p (fun _ : ArithmeticRothCarrier R => n) _ (inlCastSucc R i) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X (R := ResidueGeometry.PrimeFieldClosure p) _ _
  · rw [aevalIdentityEqZero_19 p (arithmeticRoth_2 n) _ i h,
      aevalIdentityEqZero_19 p (fun _ : ArithmeticRothCarrier R => n) _ (inlCastSucc R i) h, map_zero]

theorem wittVectorEqAevalIdentity_7 (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittVector.map (subfieldInProof_50 p n R F).toRingHom (aevalIdentity p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) (some 2)) =
      aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (Sum.inl 2) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [aevalIdentityEqElimInr_5 p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      aevalIdentityEqElimInr_5 p (fun _ : ArithmeticRothCarrier R => n) _ (Sum.inl 2) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  · rw [aevalIdentityEqZero_19 p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      aevalIdentityEqZero_19 p (fun _ : ArithmeticRothCarrier R => n) _ (Sum.inl 2) h, map_zero]

theorem coeffEqSubfield (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) {j : ℕ} (hj : j < n) :
    subfieldInProof_50 p n R F ((wittVectorSubfield_13 p n).coeff j) = subfieldInProof_27 p n R ((wittVectorSubfield_2 p n F).coeff j) := by
  set U := aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)
  have hg : WittVector.truncate n (WittVector.map (subfieldInProof_50 p n R F).toRingHom
      (aevalIdentity p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) none)) =
      WittVector.truncate n (subfieldInProof_19 p n R F (Sum.inl 0)) := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      aevalIdentityEqElimInr_5 p (fun _ : Option (Fin 3) => n) _ none i.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  have hrel : subfieldInProof_19 p n R F (Sum.inl 0) = U (Sum.inl 2) - aeval (fun i => U (inlCastSucc R i)) F := by
    simp only [subfieldInProof_19, mvPolynomialInProof_121, Sum.elim_inl, Matrix.cons_val_zero, map_sub, aeval_X, aeval_rename]
    rfl
  have hform : WittVector.map (subfieldInProof_27 p n R).toRingHom (wittVectorSubfield_2 p n F) = aeval (fun i => U (inlCastSucc R i)) F := by
    rw [wittVectorSubfield_2, wittVectorEqAeval_4]
    simp only [wittVectorEqAevalIdentity_8, U]
  calc subfieldInProof_50 p n R F ((wittVectorSubfield_13 p n).coeff j)
      = (WittVector.map (subfieldInProof_50 p n R F).toRingHom (wittVectorSubfield_13 p n)).coeff j :=
        (WittVector.map_coeff _ _ _).symm
    _ = (WittVector.truncate n (WittVector.map (subfieldInProof_50 p n R F).toRingHom (wittVectorSubfield_13 p n))).coeff ⟨j, hj⟩ :=
        by rw [WittVector.coeff_truncate]
    _ = (WittVector.truncate n (U (Sum.inl 2) - subfieldInProof_19 p n R F (Sum.inl 0))).coeff ⟨j, hj⟩ := by
        rw [wittVectorSubfield_13, map_sub, map_sub, map_sub, hg, wittVectorEqAevalIdentity_7]
    _ = (U (Sum.inl 2) - subfieldInProof_19 p n R F (Sum.inl 0)).coeff j := by
        rw [WittVector.coeff_truncate]
    _ = subfieldInProof_27 p n R ((wittVectorSubfield_2 p n F).coeff j) := by
        rw [hrel, sub_sub_cancel, ← hform, WittVector.map_coeff]
        rfl

end

section
variable (p : ℕ) [Fact p.Prime]

theorem coeffMemSubmoduleDep_21 (n : ℕ) {j : ℕ} (hj : j < n) :
    (wittVectorSubfield_13 p n).coeff j ∈
      submoduleDep_2 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) arithmeticRoth_55 ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have h1 : IsWeightedHomogeneous arithmeticRoth_124 (X (some 2) : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [arithmeticRoth_124] using isWeightedHomogeneous_X ℤ arithmeticRoth_124 (some 2 : Option (Fin 3))
  have h2 : IsWeightedHomogeneous arithmeticRoth_124 (X none : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [arithmeticRoth_124] using isWeightedHomogeneous_X ℤ arithmeticRoth_124 (none : Option (Fin 3))
  have h := submoduleDepMemRestrictSupportIff p (Option (Fin 3)) arithmeticRoth_124 n 1 j _ (h1.sub h2) hj
  have e1 : aeval (aevalIdentity p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p))
      (X (some 2) - X none : MvPolynomial (Option (Fin 3)) ℤ) = wittVectorSubfield_13 p n := by
    simp [wittVectorSubfield_13]
  have e2 : (fun l => (arithmeticRoth_124 l : ℝ)) = arithmeticRoth_55 := by
    funext l
    simp only [arithmeticRoth_124, arithmeticRoth_55]
    split_ifs <;> simp
  rw [e1, e2, Nat.cast_one, one_mul] at h
  exact h

theorem exists_liftImpl (n R t : ℕ) (F : MvPolynomial (Fin 2) ℤ) {B : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)}
    (hB : B ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield_2 p n F) t) :
    ∃ Q ∈ submoduleDep_3 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) arithmeticRoth_55 t,
      subfieldInProof_50 p n R F Q = subfieldInProof_27 p n R B := by
  have hnn : ∀ l, 0 ≤ arithmeticRoth_55 l := fun l => by
    simp only [arithmeticRoth_55]
    split_ifs <;> norm_num
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨SubalgebraMatrixCondition_3, hAevalEqZero_3, rfl⟩ := hx
    refine ⟨ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVectorSubfield_13 p n) SubalgebraMatrixCondition_3, ?_, ?_⟩
    · rw [SubalgebraMatrixCondition_3.as_sum, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hm := monomialMemSubmoduleDep_7 p (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVectorSubfield_13 p n))
        (ω := 1) (ω' := arithmeticRoth_55) (fun v => by
          have e : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVectorSubfield_13 p n) (X v) =
              (wittVectorSubfield_13 p n).coeff v.1.2 := aeval_X _ _
          rw [e]
          simpa [natDegreeBound] using coeffMemSubmoduleDep_21 p n v.2) a (SubalgebraMatrixCondition_3.coeff a)
      rw [depIffSupport_3]
      intro b hb
      rw [depIffSupport_2.1 hm b hb]
      exact depIffSupport_3.1 hAevalEqZero_3 a ha
    · have hc : (subfieldInProof_50 p n R F).comp (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVectorSubfield_13 p n)) =
          (subfieldInProof_27 p n R).comp (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Unit => n) (fun _ => wittVectorSubfield_2 p n F)) := by
        apply MvPolynomial.algHom_ext
        intro v
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        erw [aeval_X, aeval_X]
        exact coeffEqSubfield p n R F v.2
      exact AlgHom.congr_fun hc SubalgebraMatrixCondition_3
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    obtain ⟨Q', hQ', complexInProof_11⟩ := hy
    exact ⟨Q + Q', add_mem hQ hQ', by rw [map_add, map_add, hQx, complexInProof_11]⟩
  | smul c x _ hx =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    refine ⟨subfieldInProof_106 p n c * Q, ?_, ?_⟩
    · have h0 : subfieldInProof_106 p n c ∈ submoduleDep_3 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) arithmeticRoth_55 0 :=
        depIffSupport_3.2 fun b _ => degreeNonneg hnn b
      simpa using mulMemDep_4 h0 hQ
    · rw [map_mul, ← AlgHom.comp_apply, subfieldIdentity_40, hQx, smul_eq_mul, map_mul]

end

theorem existsLiftSupport : PrimeMvPolynomialCondition_62 := by
  intro p _ n d t R F A E hF hA isIntegralInProof_181
  classical
  obtain ⟨Q, elimInProof_170, hOneLeMul_3⟩ := exists_liftImpl p n R t F isIntegralInProof_181
  set MvPolynomialIsAlgClosedCondition := ∑ a ∈ Q.support.filter (fun a => asIdealEqP p (arithmeticRoth_45 d) a = E), monomial a (Q.coeff a) with hMulEqMulComm
  set supportFilter_10 := ∑ a ∈ Q.support.filter (fun a => ¬ asIdealEqP p (arithmeticRoth_45 d) a = E), monomial a (Q.coeff a) with negYInProof
  have hsplit : Q = MvPolynomialIsAlgClosedCondition + supportFilter_10 := by
    rw [hMulEqMulComm, negYInProof, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hgr := submoduleDepMembership_21 p n R d F hF
  have hsupp : ∀ (a : ProjectiveVarietiesCondition (fun _ : Option (Fin 3) => n)) (c : ResidueGeometry.PrimeFieldClosure p),
      ∀ b ∈ (monomial a c : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Option (Fin 3) => n)).support, b = a :=
    fun a c b hb => Finset.mem_singleton.1 (support_monomial_subset hb)
  have hPowEqOneLePow_56 : MvPolynomialIsAlgClosedCondition ∈ submoduleDep_2 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_45 d) E := by
    rw [hMulEqMulComm]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [depIffSupport_2]
    intro b hb
    rw [hsupp a _ b hb]
    exact (Finset.mem_filter.1 ha).2
  have hSubmoduleDepEqBy_12 : MvPolynomialIsAlgClosedCondition ∈ submoduleDep_3 p (fun _ : Option (Fin 3) => n) (ResidueGeometry.PrimeFieldClosure p) arithmeticRoth_55 t := by
    rw [hMulEqMulComm]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [depIffSupport_3]
    intro b hb
    rw [hsupp a _ b hb]
    exact depIffSupport_3.1 elimInProof_170 a (Finset.mem_filter.1 ha).1
  refine ⟨MvPolynomialIsAlgClosedCondition, Submodule.mem_inf.2 ⟨hPowEqOneLePow_56, hSubmoduleDepEqBy_12⟩, ?_⟩
  have hA3 : subfieldInProof_27 p n R A ∈
      submoduleDep_2 p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (fun l => (inlInProof_51 R d l : ℝ)) E := by
    refine submoduleDepMembership_24 p (subfieldInProof_27 p n R) (ω := 1) (fun v => ?_) hA
    obtain ⟨⟨i, j⟩, hj⟩ := v
    have hw : (inlInProof_51 R d (inlCastSucc R i) : ℝ) = 1 := by
      fin_cases i <;> simp [inlInProof_51, inlCastSucc, Fin.ext_iff]
    have hx : subfieldInProof_27 p n R (X ⟨(i, j), hj⟩) =
        X (R := ResidueGeometry.PrimeFieldClosure p) (σ := elimInr (fun _ : ArithmeticRothCarrier R => n)) ⟨(inlCastSucc R i, j), hj⟩ :=
      rename_X (R := ResidueGeometry.PrimeFieldClosure p) _ _
    have key := depMembership_12 p (K := ResidueGeometry.PrimeFieldClosure p) (fun l => (inlInProof_51 R d l : ℝ))
      (dep := fun _ : ArithmeticRothCarrier R => n) ⟨(inlCastSucc R i, j), hj⟩
    rw [hx]
    convert key using 2
    show (1 : Fin 2 → ℝ) i * _ = (inlInProof_51 R d (inlCastSucc R i) : ℝ) * _
    rw [hw]
    rfl
  have hSubfieldMembership_3 : subfieldInProof_50 p n R F MvPolynomialIsAlgClosedCondition ∈
      submoduleDep_2 p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (fun l => (inlInProof_51 R d l : ℝ)) E :=
    submoduleDepMembership_24 p (subfieldInProof_50 p n R F) hgr hPowEqOneLePow_56
  have hRestrictSupportMembership : subfieldInProof_50 p n R F supportFilter_10 ∈ restrictSupport (ResidueGeometry.PrimeFieldClosure p)
      {b | asIdealEqP p (fun l => (inlInProof_51 R d l : ℝ)) b ≠ E} := by
    rw [negYInProof, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 := monomialMemSubmoduleDep_7 p (subfieldInProof_50 p n R F) hgr a (Q.coeff a)
    rw [mem_restrictSupport_iff]
    intro b hb
    rw [Set.mem_setOf_eq, depIffSupport_2.1 h1 b hb]
    exact (Finset.mem_filter.1 ha).2
  have hsum : subfieldInProof_50 p n R F MvPolynomialIsAlgClosedCondition + subfieldInProof_50 p n R F supportFilter_10 = subfieldInProof_27 p n R A := by
    rw [← map_add, ← hsplit, hOneLeMul_3]
  have hZImpl : subfieldInProof_50 p n R F MvPolynomialIsAlgClosedCondition - subfieldInProof_27 p n R A = -subfieldInProof_50 p n R F supportFilter_10 := by
    rw [← hsum]
    ring
  have hZ1 := sub_mem hSubfieldMembership_3 hA3
  have hZ2 : subfieldInProof_50 p n R F MvPolynomialIsAlgClosedCondition - subfieldInProof_27 p n R A ∈ restrictSupport (ResidueGeometry.PrimeFieldClosure p)
      {b | asIdealEqP p (fun l => (inlInProof_51 R d l : ℝ)) b ≠ E} := by
    rw [hZImpl]
    exact neg_mem hRestrictSupportMembership
  have hZ0 : subfieldInProof_50 p n R F MvPolynomialIsAlgClosedCondition - subfieldInProof_27 p n R A = 0 := by
    ext b
    rw [MvPolynomial.coeff_zero]
    by_contra hNeInProof
    have hb : b ∈ (subfieldInProof_50 p n R F MvPolynomialIsAlgClosedCondition - subfieldInProof_27 p n R A).support := mem_support_iff.2 hNeInProof
    exact ((mem_restrictSupport_iff _).1 hZ2 (Finset.mem_coe.2 hb)) (depIffSupport_2.1 hZ1 b hb)
  exact sub_eq_zero.1 hZ0

end Arithmetic.Roth
