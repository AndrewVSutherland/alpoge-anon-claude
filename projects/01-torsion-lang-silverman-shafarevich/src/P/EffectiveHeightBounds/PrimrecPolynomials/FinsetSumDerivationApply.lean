module
public import P.EffectiveHeightBounds.PrimrecPolynomials.IsPoint
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.LeibnizPowGhostComponentTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section ExpSymSubmoduleValuationSubringData

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]

def depthInProof_2 (l : ι) : elimInr (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def depthInProof_5 (l : ι) : elimInr (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def mvPolynomialSubfield_5 : MvPolynomial ι ℤ →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) :=
  eval₂Hom (Int.castRingHom _) fun l => X (depthInProof_2 l)

def derivationSubfield_2 (l : ι) :
    Derivation (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
      (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :=
  pderiv (depthInProof_2 l) - (X (depthInProof_2 l) ^ (p - 1) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) •
    pderiv (depthInProof_5 l)

theorem coeffEqMvPolynomial_3 (V : DependentEqnMvPolynomialDependent ι) (i : V.dependent) :
    (V.evalEqZero_4 p i).coeff 0 = mvPolynomialSubfield_5 p (V.eqn i) := by
  have h : (WittVector.constantCoeff (p := p)
      (R := idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))).comp
      (aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p))).toRingHom = mvPolynomialSubfield_5 p := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [mvPolynomialSubfield_5, depthInProof_2, aevalIdentity]
  exact DFunLike.congr_fun h (V.eqn i)

omit [DecidableEq ι] in
theorem depthIff_2 {l m : ι} : depthInProof_2 m = depthInProof_2 l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : elimInr (fun _ : ι => 2) => v.1.1) h
    simpa [depthInProof_2] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem depthIff {l m : ι} : depthInProof_5 m = depthInProof_5 l ↔ m = l := by
  constructor
  · intro h
    have := congrArg (fun v : elimInr (fun _ : ι => 2) => v.1.1) h
    simpa [depthInProof_5] using this
  · rintro rfl; rfl

omit [DecidableEq ι] in
theorem depthDistinct (l m : ι) : depthInProof_5 m ≠ depthInProof_2 l := by
  intro h
  have := congrArg (fun v : elimInr (fun _ : ι => 2) => v.1.2) h
  simp [depthInProof_2, depthInProof_5] at this

def derivationInProof_110 (l : ι) :
    Derivation ℤ (idealMvPowerSeries ℤ (fun _ : ι => 2)) (idealMvPowerSeries ℤ (fun _ : ι => 2)) :=
  pderiv (depthInProof_2 l) - (X (depthInProof_2 l) ^ (p - 1) : idealMvPowerSeries ℤ (fun _ : ι => 2)) • pderiv (depthInProof_5 l)

omit [DecidableEq ι] in
theorem aevalIdentityEqWittVector_3 (l : ι) :
    aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) l =
      WittVector.map (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)))
        (aevalIdentity p (fun _ : ι => 2) ℤ l) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  unfold aevalIdentity
  rw [WittVector.coeff_mk, WittVector.coeff_mk]
  split_ifs
  · exact (map_X _ _).symm
  · exact (map_zero _).symm

theorem aevalIdentity_43 {σ R S : Type} [CommRing R] [CommRing S] (k : R →+* S)
    (x : σ → R) (f : MvPolynomial σ ℤ) : k (aeval x f) = aeval (fun s => k (x s)) f := by
  have := MvPolynomial.comp_aeval (R := ℤ) x k.toIntAlgHom
  exact DFunLike.congr_fun this f

theorem wittVectorIdentity_163 (V : DependentEqnMvPolynomialDependent ι) (i : V.dependent) :
    V.evalEqZero_4 p i = WittVector.map (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)))
      (aeval (aevalIdentity p (fun _ : ι => 2) ℤ) (V.eqn i)) := by
  unfold DependentEqnMvPolynomialDependent.evalEqZero_4
  rw [aevalIdentity_43]
  exact congrArg (fun x => aeval x (V.eqn i)) (funext (aevalIdentityEqWittVector_3 p))

theorem wittVectorEqCoeff_24 {R : Type} [CommRing R] (w : WittVector p R) :
    WittVector.ghostComponent 1 w = w.coeff 0 ^ p + (p : R) * w.coeff 1 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_one]
  simp
  ring

omit [DecidableEq ι] [Fact p.Prime] in
theorem derivationEqZero_18 (l m : ι) :
    derivationInProof_110 p l (X (depthInProof_2 m) ^ p + (p : idealMvPowerSeries ℤ (fun _ : ι => 2)) * X (depthInProof_5 m)) = 0 := by
  classical
  by_cases h : m = l
  · subst h
    simp [derivationInProof_110, Derivation.leibniz_pow, pderiv_X, depthDistinct]
    ring
  · simp [derivationInProof_110, Derivation.leibniz_pow, pderiv_X, Pi.single_apply, depthIff_2, h,
      depthDistinct]
    intro hmn
    exact absurd (depthIff.1 hmn) h

omit [DecidableEq ι] [Fact p.Prime] in
theorem derivationEqZero_17 (l : ι) (f : MvPolynomial ι ℤ) :
    derivationInProof_110 p l (aeval (fun m => X (depthInProof_2 m) ^ p +
      (p : idealMvPowerSeries ℤ (fun _ : ι => 2)) * X (depthInProof_5 m)) f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f m hf =>
    rw [map_mul, Derivation.leibniz, hf, aeval_X, derivationEqZero_18]
    simp

omit [DecidableEq ι] in
theorem derivationEqAeval_10 (l : ι) (f : MvPolynomial ι ℤ) :
    derivationInProof_110 p l ((aeval (aevalIdentity p (fun _ : ι => 2) ℤ) f).coeff 1) =
      -((aeval (aevalIdentity p (fun _ : ι => 2) ℤ) f).coeff 0 ^ (p - 1) *
        derivationInProof_110 p l ((aeval (aevalIdentity p (fun _ : ι => 2) ℤ) f).coeff 0)) := by
  set w := aeval (aevalIdentity p (fun _ : ι => 2) ℤ) f
  have hg : WittVector.ghostComponent 1 w = aeval (fun m => X (depthInProof_2 m) ^ p +
      (p : idealMvPowerSeries ℤ (fun _ : ι => 2)) * X (depthInProof_5 m)) f := by
    rw [aevalIdentity_43]
    refine congrArg (fun x => aeval x f) (funext fun m => ?_)
    rw [wittVectorEqCoeff_24]
    unfold aevalIdentity
    rw [WittVector.coeff_mk]
    simp [depthInProof_2, depthInProof_5]
  rw [wittVectorEqCoeff_24] at hg
  have h0 := congrArg (derivationInProof_110 p l) hg
  rw [derivationEqZero_17, map_add, Derivation.leibniz_pow, Derivation.leibniz,
    Derivation.map_natCast] at h0
  have hp : (p : idealMvPowerSeries ℤ (fun _ : ι => 2)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : (p : idealMvPowerSeries ℤ (fun _ : ι => 2)) * (w.coeff 0 ^ (p - 1) * derivationInProof_110 p l (w.coeff 0) +
      derivationInProof_110 p l (w.coeff 1)) = 0 := by
    rw [← h0]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_left hp
  linear_combination h2

omit [DecidableEq ι] in
theorem derivationSubfieldEqMvPolynomial (l : ι) (c : idealMvPowerSeries ℤ (fun _ : ι => 2)) :
    derivationSubfield_2 p l (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) c) =
      MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) (derivationInProof_110 p l c) := by
  simp [derivationSubfield_2, derivationInProof_110, pderiv_map]

theorem derivationSubfieldEqCoeff_2 (V : DependentEqnMvPolynomialDependent ι) (i : V.dependent) (l : ι) :
    derivationSubfield_2 p l ((V.evalEqZero_4 p i).coeff 1) =
      -((V.evalEqZero_4 p i).coeff 0 ^ (p - 1) * derivationSubfield_2 p l ((V.evalEqZero_4 p i).coeff 0)) := by
  rw [wittVectorIdentity_163, WittVector.map_coeff, WittVector.map_coeff, derivationSubfieldEqMvPolynomial, derivationSubfieldEqMvPolynomial,
    derivationEqAeval_10]
  simp

omit [DecidableEq ι] in
theorem injectiveDepth : Function.Injective (depthInProof_2 (ι := ι)) := by
  intro a b h
  simpa [depthInProof_2] using congrArg (fun v : elimInr (fun _ : ι => 2) => v.1.1) h

omit [DecidableEq ι] in
theorem renameIdentity_36 (f : MvPolynomial ι ℤ) :
    mvPolynomialSubfield_5 p f = rename depthInProof_2 (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) f) := by
  have h : (mvPolynomialSubfield_5 p : MvPolynomial ι ℤ →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) =
      (rename depthInProof_2 : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p) →ₐ[ResidueGeometry.PrimeFieldClosure p]
        idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)).toRingHom.comp
                (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p))) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvPolynomialSubfield_5]
    · intro i
      simp [mvPolynomialSubfield_5]
  exact RingHom.congr_fun h f

omit [DecidableEq ι] in
theorem derivationSubfieldEqPderiv (l : ι) (f : MvPolynomial ι ℤ) :
    derivationSubfield_2 p l (mvPolynomialSubfield_5 p f) = mvPolynomialSubfield_5 p (pderiv l f) := by
  classical
  rw [renameIdentity_36, renameIdentity_36]
  simp only [derivationSubfield_2, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  rw [pderiv_rename injectiveDepth, pderiv_map]
  have h : pderiv (depthInProof_5 l)
      (rename depthInProof_2 (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) f)) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hvImpl
    obtain ⟨m, _, hm⟩ := Finset.mem_image.1 (vars_rename _ _ hvImpl)
    have := congrArg (fun v : elimInr (fun _ : ι => 2) => v.1.2) hm
    simp [depthInProof_2, depthInProof_5] at this
  rw [h, mul_zero, sub_zero]

theorem subfieldEqMvPolynomial (V : DependentEqnMvPolynomialDependent ι) : V.subfieldInProof_11 p = mvPolynomialSubfield_5 p V.Δ ^ p := by
  have h : (grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)).toRingHom.comp
      (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p))) =
      (frobenius (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) p).comp (mvPolynomialSubfield_5 p) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp [mvPolynomialSubfield_5, depthInProof_2, grpOver, aevalIdentity, frobenius_def]
  exact DFunLike.congr_fun h V.Δ

omit [DecidableEq ι] in
theorem depIdentity_4 (u : ι) :
    grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) = X (depthInProof_2 u) ^ p := by
  simp [grpOver, aevalIdentity, depthInProof_2]

omit [DecidableEq ι] in
theorem subfieldEqEval (z : ι → ℤ) (f : MvPolynomial ι ℤ) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) (mvPolynomialSubfield_5 p f) =
      (eval z f : ResidueGeometry.PrimeFieldClosure p) := by
  have h : (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z)).toRingHom.comp
      (mvPolynomialSubfield_5 p) = (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)).comp (MvPolynomial.eval z) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, mvPolynomialSubfield_5, coe_eval₂Hom, eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, aeval_X, eval_X, eq_intCast]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) (z l)
  exact DFunLike.congr_fun h f

omit [DecidableEq ι] in
theorem elimInrEqPow_2 (l : ι) : natDegreeBound p (depthInProof_2 l) = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, depthInProof_2]
  field_simp
  ring

omit [DecidableEq ι] in
theorem depthEqOne (l : ι) : natDegreeBound p (depthInProof_5 l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, depthInProof_5]
  field_simp

omit [DecidableEq ι] in
theorem submoduleDepMembership_6 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1)
    (f : MvPolynomial ι ℤ) :
    mvPolynomialSubfield_5 p f ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω (f.totalDegree / p) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [renameIdentity_36, depIffSupport]
  intro a ha
  rw [support_rename_of_injective injectiveDepth] at ha
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
  have coeffInProof_52 := le_totalDegree (support_map_subset _ _ hm)
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  calc (m.sum fun l c => c • (ω (depthInProof_2 l).1.1 * natDegreeBound p (depthInProof_2 l)))
      ≤ m.sum fun _ c => (c : ℝ) / p := by
        unfold Finsupp.sum
        refine Finset.sum_le_sum fun l _ => ?_
        dsimp only
        rw [elimInrEqPow_2, nsmul_eq_mul]
        have h1 : ω (depthInProof_2 l).1.1 * (1 / (p : ℝ)) ≤ 1 / p :=
          mul_le_of_le_one_left (by positivity) (hω l).2
        calc (m l : ℝ) * (ω (depthInProof_2 l).1.1 * (1 / p)) ≤ (m l : ℝ) * (1 / p) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (m l : ℝ) / p := by ring
    _ = ((m.sum fun _ c => c : ℕ) : ℝ) / p := by
        unfold Finsupp.sum
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ f.totalDegree / p := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast coeffInProof_52) hp.le

omit [DecidableEq ι] in
theorem qMemDep {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ')
    {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hF : F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω γ) :
    F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hF a ha).trans h

omit [DecidableEq ι] in
theorem monomialMemSubmoduleDep_10 {ω : ι → ℝ} {γ : ℝ} (s : ProjectiveVarietiesCondition (fun _ : ι => 2))
    (c : ResidueGeometry.PrimeFieldClosure p) (h : asIdealEqP p ω s ≤ γ) :
    monomial s c ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω γ := by
  classical
  refine depIffSupport.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact h

omit [DecidableEq ι] in
theorem depMembership_6 {ω : ι → ℝ} (v : elimInr (fun _ : ι => 2)) :
    (X v : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) ∈
      submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω (ω v.1.1 * natDegreeBound p v) :=
  monomialMemSubmoduleDep_10 p _ _ (by simp [asIdealEqP, Finsupp.weight_single])

omit [DecidableEq ι] in
theorem pderivMemSubmoduleDep {ω : ι → ℝ} (v : elimInr (fun _ : ι => 2))
    {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω d) :
    pderiv v F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω (d - ω v.1.1 * natDegreeBound p v) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [pderiv_monomial]
  by_cases hsvImpl : s v = 0
  · simp [hsvImpl]
  · apply monomialMemSubmoduleDep_10
    have h1 : Finsupp.single v 1 ≤ s := by
      simpa [Finsupp.single_le_iff] using Nat.one_le_iff_ne_zero.2 hsvImpl
    have h2 := mLeAdd (p := p) ω (s - Finsupp.single v 1) (Finsupp.single v 1)
    rw [tsub_add_cancel_of_le h1] at h2
    have h3 : asIdealEqP p ω (Finsupp.single v 1) = ω v.1.1 * natDegreeBound p v := by
      simp [asIdealEqP, Finsupp.weight_single]
    have h4 := depIffSupport.1 hF s hs
    linarith

omit [DecidableEq ι] in
theorem derivationSubfieldMemSubmoduleDep_2 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) (l : ι)
    {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω d) :
    derivationSubfield_2 p l F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω d := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp : (0 : ℝ) < p := by linarith
  simp only [derivationSubfield_2, Derivation.coe_sub, Pi.sub_apply, Derivation.smul_apply, smul_eq_mul]
  refine Submodule.sub_mem _ ?_ ?_
  · refine qMemDep p ?_ (pderivMemSubmoduleDep p (depthInProof_2 l) hF)
    have : 0 ≤ ω (depthInProof_2 l).1.1 * natDegreeBound p (depthInProof_2 l) :=
      mul_nonneg (hω l) (valuePos_16 (p := p) _).le
    linarith
  · have h := mulMemDep (powMemDep (depMembership_6 p (ω := ω) (depthInProof_2 l)) (p - 1))
      (pderivMemSubmoduleDep p (depthInProof_5 l) hF)
    refine qMemDep p ?_ h
    rw [elimInrEqPow_2, depthEqOne, Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    have h0 : ω (depthInProof_2 l).1.1 = ω l := rfl
    have h0Impl : ω (depthInProof_5 l).1.1 = ω l := rfl
    rw [h0, h0Impl]
    have e : ((p : ℝ) - 1) * (ω l * (1 / p)) = ω l - ω l / p := by
      field_simp
    have : 0 ≤ ω l / p := div_nonneg (hω l) hp.le
    rw [e]
    linarith

omit [DecidableEq ι] in
theorem depthMemSubmoduleDep {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι)
    (a : ℕ) :
    (X (depthInProof_2 u) ^ p) ^ a ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine qMemDep p ?_ (powMemDep (powMemDep (depMembership_6 p (ω := ω) (depthInProof_2 u)) p) a)
  rw [elimInrEqPow_2]
  have h0 : ω (depthInProof_2 u).1.1 = ω u := rfl
  rw [h0]
  have e : (p : ℝ) * (ω u * (1 / p)) = ω u := by
    field_simp
  rw [e]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hω u).2

end ExpSymSubmoduleValuationSubringData

section MatrixMvPolynomialCondition_2

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : DependentEqnMvPolynomialDependent ι)

def matrixDependent : Matrix V.dependent V.dependent (MvPolynomial ι ℤ) :=
  Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)

def mvPolynomialInProof_378 : MvPolynomial ι ℤ := Classical.choose V.hMatrixDivisibility

def mvPolynomialInProof_315 (l i : V.dependent) : MvPolynomial ι ℤ :=
  mvPolynomialInProof_378 V * (matrixDependent V).adjugate l i

theorem mvPolynomialIdentity_626 (i j : V.dependent) :
    ∑ l, mvPolynomialInProof_315 V l i * pderiv (l : ι) (V.eqn j) = if i = j then V.Δ else 0 := by
  have hc := Classical.choose_spec V.hMatrixDivisibility
  have hm : ∑ l, (matrixDependent V).adjugate l i * matrixDependent V j l =
      ((matrixDependent V) * (matrixDependent V).adjugate) j i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hm
  have hs : ∑ l, mvPolynomialInProof_315 V l i * pderiv (l : ι) (V.eqn j) =
      mvPolynomialInProof_378 V * ∑ l, (matrixDependent V).adjugate l i * matrixDependent V j l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [mvPolynomialInProof_315, matrixDependent, mul_assoc]
  rw [hs, hm]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, mul_one]
    rw [mul_comm]
    exact hc.symm
  · simp only [h, Ne.symm h, ↓reduceIte, mul_zero]

def derivationSubfield [Fintype V.dependent] (i : V.dependent) :
    Derivation (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
      (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :=
  ∑ l, mvPolynomialSubfield_5 p (mvPolynomialInProof_315 V l i) • derivationSubfield_2 p (l : ι)

theorem finset_sum_derivation_apply {s : Finset V.dependent}
    (f : V.dependent → Derivation (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
      (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))) (x : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :
    (∑ l ∈ s, f l) x = ∑ l ∈ s, f l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem derivationSubfieldIdentity [Fintype V.dependent] (i j : V.dependent) :
    derivationSubfield p V i ((V.evalEqZero_4 p j).coeff 0) = if i = j then mvPolynomialSubfield_5 p V.Δ else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  rw [derivationSubfield, finset_sum_derivation_apply, coeffEqMvPolynomial_3]
  simp_rw [Derivation.smul_apply, derivationSubfieldEqPderiv, smul_eq_mul, ← map_mul, ← map_sum,
    mvPolynomialIdentity_626, apply_ite (mvPolynomialSubfield_5 p), map_zero]

theorem derivationSubfieldEqCoeff [Fintype V.dependent] (i j : V.dependent) :
    derivationSubfield p V i ((V.evalEqZero_4 p j).coeff 1) =
      if i = j then -((V.evalEqZero_4 p j).coeff 0 ^ (p - 1) * mvPolynomialSubfield_5 p V.Δ) else 0 := by
  obtain rfl : ‹Fintype V.dependent› = Finset.Subtype.fintype V.dependent :=
    Subsingleton.elim _ _
  have h0 := derivationSubfieldIdentity p V i j
  rw [derivationSubfield, finset_sum_derivation_apply] at h0 ⊢
  simp_rw [Derivation.smul_apply, derivationSubfieldEqCoeff_2, smul_eq_mul, mul_neg,
    Finset.sum_neg_distrib, mul_left_comm _ ((V.evalEqZero_4 p j).coeff 0 ^ (p - 1)),
    ← Finset.mul_sum]
  simp_rw [Derivation.smul_apply, smul_eq_mul] at h0
  rw [h0]
  split_ifs <;> simp

theorem derivationSubfieldMemSubmoduleDep [Fintype V.dependent] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) {e : ℕ}
    (he : ∀ l, (mvPolynomialInProof_315 V l i).totalDegree ≤ e) {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    {d : ℝ} (hF : F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω d) :
    derivationSubfield p V i F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω (d + e / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [derivationSubfield, finset_sum_derivation_apply]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  refine qMemDep p ?_ (mulMemDep (submoduleDepMembership_6 p hω (mvPolynomialInProof_315 V l i))
    (derivationSubfieldMemSubmoduleDep_2 p (fun l => (hω l).1) (l : ι) hF))
  have : ((mvPolynomialInProof_315 V l i).totalDegree : ℝ) / p ≤ e / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast he l) hp.le
  linarith

end MatrixMvPolynomialCondition_2

end Arithmetic.AbelianHeights.LeibnizPowGhostComponentTheory
