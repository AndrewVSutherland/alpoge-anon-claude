import P.AbcPolynomialMethod.GrowthSteps.IsAdmissible
import P.AbcPolynomialMethod.GrowthSteps.WittVectorWittVector

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps.WittVectorCondition_3
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem qMemDep_3 {x y : ℝ} (h : x ≤ y) {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K 1 x) :
    Q ∈ submoduleDep p dep K 1 y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depMembership_5 (r : K) : (C r : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 :=
  depIffSupport.2 fun a ha => by
    rw [C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [asIdealEqP]

theorem depMembership_2 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 := by
  simpa using depMembership_5 (p := p) (dep := dep) (1 : K)

theorem depMembership_6 (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 (natDegreeBound p v) :=
  depIffSupport.2 fun a ha => by
    have e : (X v : idealMvPowerSeries K dep) = monomial (Finsupp.single v 1) 1 := rfl
    rw [e] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [asIdealEqP, Finsupp.weight_apply]

theorem prodMemDep_3 {κ : Type} (s : Finset κ) (x : κ → idealMvPowerSeries K dep) (e : κ → ℕ) (w : κ → ℝ)
    (h : ∀ i ∈ s, x i ∈ submoduleDep p dep K 1 (w i)) :
    ∏ i ∈ s, x i ^ e i ∈ submoduleDep p dep K 1 (∑ i ∈ s, (e i : ℝ) * w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_2 (p := p) (dep := dep) (K := K)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep (powMemDep (h i (Finset.mem_insert_self i s)) (e i))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aevalMemDep {ι' : Type} {naturalInProof_37 : ι' → ℕ} (x : elimInr dep → idealMvPowerSeries K naturalInProof_37)
    (hx : ∀ v, x v ∈ submoduleDep p naturalInProof_37 K 1 (natDegreeBound p v)) {β : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K 1 β) :
    aeval x Q ∈ submoduleDep p naturalInProof_37 K 1 β := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h1 := mulMemDep (depMembership_5 (p := p) (dep := naturalInProof_37) (Q.coeff a))
    (prodMemDep_3 a.support x (fun v => a v) (fun v => natDegreeBound p v) fun v _ => hx v)
  refine qMemDep_3 ?_ h1
  have h2 := depIffSupport.1 hQ a ha
  simpa [asIdealEqP, Finsupp.weight_apply, Finsupp.sum] using h2

theorem evalMemDep {σ : Type} (P : MvPolynomial σ ℤ) (x : σ → idealMvPowerSeries K dep) {w : ℝ} (hw : 0 ≤ w)
    (hx : ∀ i, x i ∈ submoduleDep p dep K 1 w) : eval₂ (Int.castRingHom _) x P ∈ submoduleDep p dep K 1
        (P.totalDegree * w) := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : (Int.castRingHom (idealMvPowerSeries K dep) (P.coeff a)) = C ((P.coeff a : ℤ) : K) := by simp
  rw [hc]
  have h1 := mulMemDep (depMembership_5 (p := p) (dep := dep) ((P.coeff a : ℤ) : K))
    (prodMemDep_3 a.support x (fun i => a i) (fun _ => w) fun i _ => hx i)
  refine qMemDep_3 ?_ h1
  rw [zero_add, ← Finset.sum_mul]
  have h2 := le_totalDegree ha
  have h3 : (∑ i ∈ a.support, (a i : ℝ)) ≤ P.totalDegree := by
    exact_mod_cast (show (∑ i ∈ a.support, a i) ≤ P.totalDegree from h2)
  exact mul_le_mul_of_nonneg_right h3 hw

theorem coeffMemDep_6 {c c' : ℝ} {f g : Polynomial (idealMvPowerSeries K dep)}
    (hf : ∀ k, f.coeff k ∈ submoduleDep p dep K 1 c) (hg : ∀ k, g.coeff k ∈ submoduleDep p dep K 1 c') :
    ∀ k, (f * g).coeff k ∈ submoduleDep p dep K 1 (c + c') := fun k => by
  rw [Polynomial.coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulMemDep (hf _) (hg _)

theorem coeffMemDep_4 {κ : Type} (s : Finset κ) (f : κ → Polynomial (idealMvPowerSeries K dep)) {c : ℝ}
    (hf : ∀ i ∈ s, ∀ k, (f i).coeff k ∈ submoduleDep p dep K 1 c) :
    ∀ k, (∏ i ∈ s, f i).coeff k ∈ submoduleDep p dep K 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, Nat.cast_zero, zero_mul]
    split_ifs
    · exact depMembership_2
    · exact Submodule.zero_mem _
  | insert i s hi ih =>
    intro k
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine qMemDep_3 (le_of_eq (by push_cast; ring)) (coeffMemDep_6 (hf i
        (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) k)

theorem detMemDep {m : ℕ} (A : Matrix (Fin m) (Fin m) (Polynomial (idealMvPowerSeries K dep))) {c : ℝ}
    (hA : ∀ i j k, (A i j).coeff k ∈ submoduleDep p dep K 1 c) : ∀ k, A.det.coeff k ∈ submoduleDep p dep K 1 (m * c)
        := fun k => by
  rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have h := coeffMemDep_4 Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _) k
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ h

theorem charpolyMemDep {m : ℕ} (M : Matrix (Fin m) (Fin m) (idealMvPowerSeries K dep)) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, M i j ∈ submoduleDep p dep K 1 c) : ∀ k, M.charpoly.coeff k ∈ submoduleDep p dep K 1 (m * c) :=
  detMemDep M.charmatrix fun i j k => by
    rw [Matrix.charmatrix_apply, Polynomial.coeff_sub, Matrix.diagonal_apply, Polynomial.coeff_C]
    refine Submodule.sub_mem _ ?_ ?_
    · split_ifs
      · rw [Polynomial.coeff_X]
        split_ifs
        · exact qMemDep_3 hc depMembership_2
        · exact Submodule.zero_mem _
      · rw [Polynomial.coeff_zero]
        exact Submodule.zero_mem _
    · split_ifs
      · exact hM i j
      · exact Submodule.zero_mem _

end Degrees

def elimInr_2 {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) : elimInr fun _ : ι => n := ⟨(i, 0), hn⟩

def elimInr_26 {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : elimInr fun _ : ι => n) : elimInr fun _ : ι' => n :=
  ⟨(f u.1.1, u.1.2), u.2⟩

theorem elimInrEqPow {p : ℕ} {ι : Type} {n : ℕ} (hn : 0 < n) (i : ι) :
    natDegreeBound p (elimInr_2 hn i) = (p : ℝ) / (p : ℝ) ^ n := by
  simp [natDegreeBound, elimInr_2]

theorem elimInrIdentity_2 {p : ℕ} {ι ι' : Type} {n : ℕ} (f : ι → ι') (u : elimInr fun _ : ι => n) :
    natDegreeBound p (elimInr_26 f u) = natDegreeBound p u := by
  simp [natDegreeBound, elimInr_26]

theorem polynomialEqEval_6 {S : Type} [CommRing S] {d : ℕ} (m : Matrix (Fin d) (Fin d) S) (w : Fin d → S)
    (x : S)
    (h : m.mulVec w = x • w) (f : Polynomial S) : (Polynomial.aeval m f).mulVec w = f.eval x • w :=
        by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      Polynomial.eval_C]
  | add f g hf hg => rw [map_add, Matrix.add_mulVec, hf, hg, Polynomial.eval_add, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, h,
        Matrix.mulVec_smul, ih,
      smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring

section Points
variable {γ Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B)

theorem derivationEqEval {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S] (c : γ → WittVector p S)
    (x : ι → WittVector p S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvPolynomialInProof_13 c x P).coeff 0 =
      eval₂ (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) P := by
  have h : (WittVector.constantCoeff (p := p) (R := S)).comp (mvPolynomialInProof_13 c x) =
      eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g).coeff 0) fun i => (x i).coeff 0) := by
    rw [mvPolynomialInProof_13, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y <;> rfl
  exact DFunLike.congr_fun h P

theorem derivationIdentity_38 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x : ι
    → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : mvPolynomialInProof_13
        (fun g => f (c g)) (fun i => f (x i)) P = f (mvPolynomialInProof_13 c x
        P) := by
  rw [mvPolynomialInProof_13, mvPolynomialInProof_13, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext y
    cases y <;> rfl

theorem polynomialHomEvalGt_2 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (c : γ → S) (x :
    ι → S)
    (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalMvPolynomial
        (fun g => f (c g)) (fun i => f (x i)) (f Θ) a = f (evalMvPolynomial c x Θ a) := by
  rw [evalMvPolynomial, evalMvPolynomial, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext (derivationIdentity_38 f c x)

theorem mapZeroAevalDefGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → R} (h : AevalCondition_3 I c) : AevalCondition_3 I
        fun g => f (c g)
        := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

theorem isPointGt_2 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c T Θ v) :
    WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [derivationIdentity_38]; exact h1.map f, by rw [polynomialHomEvalGt_2, h2, map_zero],
    fun g => by rw [derivationIdentity_38, polynomialHomEvalGt_2, ← map_mul, h3]⟩

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (PrimeFieldClosure p))

def depthInProof_2 : MvPolynomial (γ ⊕ Fin s) ℤ →+* idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0)) fun i => X (elimInr_2 hn
      i))

variable {p n hn c}

theorem subfieldEqDerivation {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s) S)
    (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) T (depthInProof_2 p n hn c P) =
      (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T P).coeff 0 := by
  rw [derivationEqEval]
  have h : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T).toRingHom.comp (depthInProof_2 p n hn c) =
      eval₂Hom (Int.castRingHom S) (Sum.elim
        (fun g => (WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)).coeff 0) fun i => (T i).coeff 0) :=
            by
    rw [depthInProof_2, MvPolynomial.comp_eval₂Hom]
    congr 1
    · exact RingHom.ext_int _ _
    · funext y
      cases y with
      | inl g =>
        simp only [Sum.elim_inl, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      | inr i =>
        simp only [Sum.elim_inr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact depEqCoeff T _
  exact DFunLike.congr_fun h P

theorem depthEqWittVector {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s) S)
    (Θ : WittVector p S) :
    ((𝓜.W.map (depthInProof_2 p n hn c)).map (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T).toRingHom).eval
        (Θ.coeff 0) =
      (evalMvPolynomial
          (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T Θ 𝓜.W).coeff 0 := by
  have h : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T).toRingHom.comp (depthInProof_2 p n hn c) =
      (WittVector.constantCoeff (p := p)).comp
        (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T) :=
    RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, WittVector.constantCoeff_apply]
      exact subfieldEqDerivation T P
  rw [Polynomial.map_map, h, Polynomial.eval_map, evalMvPolynomial, ←
      WittVector.constantCoeff_apply,
    ← Polynomial.hom_eval₂, WittVector.constantCoeff_apply]

end Points

section Universal
variable {γ Φ B : Type} {s : ℕ} (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 0 < n)
  (c : γ → WittVector p (PrimeFieldClosure p))

def polynomialLocalization : Polynomial (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)) :=
  (𝓜.W.map (depthInProof_2 p n hn c)).map (algebraMap _ _)

theorem monicInProof_4 : (polynomialLocalization 𝓜 hn c).Monic :=
  (𝓜.monic.1.map _).map _

theorem isPointEqAdjoinRoot {I : Ideal (MvPolynomial γ ℤ)} (hM : AevalConditionIsUnitCondition_3 𝓜 I) (hc :
    AevalCondition_3
    I c) :
    ∃ (ComapIdentitySubmoduleCondition_2 : Pt p (Fin s) (AdjoinRoot (polynomialLocalization 𝓜 hn c)))
      (wittVectorAdjoinRoot : WittVector p (AdjoinRoot (polynomialLocalization 𝓜 hn c))) (valuationIff_5 : Pt p Φ (AdjoinRoot
               (polynomialLocalization 𝓜 hn c))),
      WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜
          (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) _) (c g)) ComapIdentitySubmoduleCondition_2 wittVectorAdjoinRoot valuationIff_5 ∧
      (∀ P, ev (PrimeFieldClosure p) (fun _ : Fin s => n) ComapIdentitySubmoduleCondition_2 P =
        algebraMap _ _ (algebraMap _ (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)) P)) ∧
      wittVectorAdjoinRoot.coeff 0 = AdjoinRoot.root _ := by
  classical
  rcases subsingleton_or_nontrivial (AdjoinRoot (polynomialLocalization 𝓜 hn c)) with hA | hA
  · have : Subsingleton (WittVector p (AdjoinRoot (polynomialLocalization 𝓜 hn c))) :=
      ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
    exact ⟨0, 0, 0, ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _
        _⟩,
      fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  set A := AdjoinRoot (polynomialLocalization 𝓜 hn c)
  set δ := depthInProof_2 p n hn c 𝓜.dl
  have : CharP A p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) A).injective p
  let ι : (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) →+* A := (algebraMap (Localization.Away δ) A).comp
      (algebraMap _ _)
  let ComapIdentitySubmoduleCondition_2 : Pt p (Fin s) A := fun i => WittVector.mk p fun j => if h : j < n then ι (X ⟨(i, j), h⟩)
      else 0
  have hTuImpl : ∀ P, ev (PrimeFieldClosure p) (fun _ : Fin s => n) ComapIdentitySubmoduleCondition_2 P =
      algebraMap _ A (algebraMap (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) (Localization.Away δ) P) := by
    have h : ev (PrimeFieldClosure p) (fun _ : Fin s => n) ComapIdentitySubmoduleCondition_2 = (IsScalarTower.toAlgHom (PrimeFieldClosure p) (Localization.Away
        δ) A).comp
        (IsScalarTower.toAlgHom (PrimeFieldClosure p) (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) (Localization.Away δ)) := by
      refine MvPolynomial.algHom_ext fun x => ?_
      rw [depEqCoeff]
      simp [ComapIdentitySubmoduleCondition_2, ι, x.2]
      rfl
    exact fun P => DFunLike.congr_fun h P
  let cc : WittVector p A →+* A := WittVector.constantCoeff
  let c' : γ → WittVector p A := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) A) (c g)
  have hc' : AevalCondition_3 I c' := mapZeroAevalDefGt (WittVector.map (algebraMap (PrimeFieldClosure p) A)) hc
  have hc0 : AevalCondition_3 I fun g => cc (c' g) := mapZeroAevalDefGt cc hc'
  set D := mvPolynomialInProof_13 c' ComapIdentitySubmoduleCondition_2 𝓜.dl with hD
  have hValuationEqOne : IsUnit (cc D) := by
    have h := subfieldEqDerivation (hn := hn) (c := c) ComapIdentitySubmoduleCondition_2 𝓜.dl
    rw [hTuImpl] at h
    rw [show cc D = D.coeff 0 from rfl, ← h]
    exact (IsLocalization.Away.algebraMap_isUnit δ).map _
  let θ : WittVector p A := WittVector.teichmuller p (AdjoinRoot.root _)
  have hValuePos_26 : θ.coeff 0 = AdjoinRoot.root _ := WittVector.teichmuller_coeff_zero p _
  have hAlgebraMapMvPolynomial : cc (evalMvPolynomial c' ComapIdentitySubmoduleCondition_2 θ 𝓜.W) = 0 := by
    have h := depthEqWittVector 𝓜 (hn := hn) (c := c) ComapIdentitySubmoduleCondition_2 θ
    have logHeightLeFinrank : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) ComapIdentitySubmoduleCondition_2).toRingHom =
        (algebraMap (Localization.Away δ) A).comp (algebraMap _ _) := RingHom.ext hTuImpl
    rw [logHeightLeFinrank, ← Polynomial.map_map, hValuePos_26] at h
    rw [show cc (evalMvPolynomial c' ComapIdentitySubmoduleCondition_2 θ 𝓜.W) = (evalMvPolynomial c' ComapIdentitySubmoduleCondition_2 θ 𝓜.W).coeff 0 from
        rfl, ← h,
        Polynomial.eval_map,
      AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (polynomialLocalization 𝓜 hn c)
  have hW' : IsUnit (cc (evalMvPolynomial c' ComapIdentitySubmoduleCondition_2 θ (Polynomial.derivative 𝓜.W))) := by
    obtain ⟨u, hu⟩ := hValuationEqOne
    have hptImpl := hM A (fun g => cc (c' g)) (fun i => cc (ComapIdentitySubmoduleCondition_2 i)) (cc θ)
      (fun f => evalMvPolynomial (fun g => cc (c' g)) (fun i => cc (ComapIdentitySubmoduleCondition_2 i)) (cc θ)
          (𝓜.el f) * ↑u⁻¹) hc0
      (by rw [derivationIdentity_38, ← hu]; exact u.isUnit) (by rw [polynomialHomEvalGt_2, hAlgebraMapMvPolynomial])
      (fun f => by rw [derivationIdentity_38, ← hu, mul_comm, mul_assoc, Units.inv_mul, mul_one])
    rw [← polynomialHomEvalGt_2]
    exact hptImpl.1
  let g : Polynomial (WittVector p A) := 𝓜.W.map (mvPolynomialInProof_13 c' ComapIdentitySubmoduleCondition_2)
  obtain ⟨wittVectorAdjoinRoot, hMulLeU, hNatDegreeOnePos⟩ := WittVectorMonotoneTheory.wittVectorWittVector_2 p A 1 g θ one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      exact hAlgebraMapMvPolynomial)
    (by rw [Polynomial.derivative_map, Polynomial.eval_map]; exact hW')
  have hIsUnitIdentity : IsUnit (D.coeff 0) := hValuationEqOne
  obtain ⟨u, hu⟩ := hValuationEqOne
  have key : cc (D * WittVector.teichmuller p (↑u⁻¹ : A) - 1) = 0 := by
    rw [map_sub, map_mul, map_one]
    change cc D * (WittVector.teichmuller p (↑u⁻¹ : A)).coeff 0 - 1 = 0
    rw [WittVector.teichmuller_coeff_zero, ← hu, Units.mul_inv, sub_self]
  obtain ⟨y, hy, -⟩ := WittVectorMonotoneTheory.wittVectorWittVector_2 p A 1 (Polynomial.C D * Polynomial.X - 1)
    (WittVector.teichmuller p (↑u⁻¹ : A)) one_pos
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, WittVector.zero_coeff]
      exact key)
    (by simpa [Polynomial.derivative_mul] using hIsUnitIdentity)
  have hDy : D * y = 1 := by
    simpa [sub_eq_zero] using hy
  refine ⟨ComapIdentitySubmoduleCondition_2, wittVectorAdjoinRoot, fun f => y * evalMvPolynomial c' ComapIdentitySubmoduleCondition_2 wittVectorAdjoinRoot (𝓜.el f),
    ⟨⟨⟨D, y, hDy, by rw [mul_comm]; exact hDy⟩, rfl⟩,
      (by rw [evalMvPolynomial, ← Polynomial.eval_map]; exact hMulLeU),
      fun f => by rw [← mul_assoc, hDy, one_mul]⟩, hTuImpl, ?_⟩
  rw [hNatDegreeOnePos 0 one_pos, hValuePos_26]

theorem normNeZero (hδ : depthInProof_2 p n hn c 𝓜.dl ≠ 0)
    (ComapIdentitySubmoduleCondition_2 : Pt p (Fin s) (AdjoinRoot (polynomialLocalization 𝓜 hn c)))
    (hTuImpl : ∀ P, ev (PrimeFieldClosure p) (fun _ : Fin s => n) ComapIdentitySubmoduleCondition_2 P =
      algebraMap _ _ (algebraMap _ (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)) P))
    (y : AdjoinRoot (polynomialLocalization 𝓜 hn c))
    (hy : ∀ (Ω : Type) [Field Ω] [Algebra (PrimeFieldClosure p) Ω] (ψ : AdjoinRoot (polynomialLocalization 𝓜 hn c) →ₐ[PrimeFieldClosure p]
        Ω),
      Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) fun i => WittVector.map (ψ : _ →+* Ω) (ComapIdentitySubmoduleCondition_2
          i)) →
        ψ y ≠ 0) :
    Algebra.norm (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)) y ≠ 0 := by
  classical
  have : IsDomain (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
  have pb := AdjoinRoot.powerBasis' (monicInProof_4 𝓜 hn c)
  have : Module.Free (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)) (AdjoinRoot (polynomialLocalization 𝓜 hn
      c)) := Module.Free.of_basis pb.basis
  have : Module.Finite (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)) (AdjoinRoot (polynomialLocalization 𝓜
      hn c)) := Module.Finite.of_basis pb.basis
  let L := Localization (nonZeroDivisors (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)))
  let subringInProof_5 := Localization (Algebra.algebraMapSubmonoid (AdjoinRoot (polynomialLocalization 𝓜 hn c))
      (nonZeroDivisors (Localization.Away (depthInProof_2 p n hn c 𝓜.dl))))
  intro hN
  have hL := Algebra.norm_localization (Localization.Away (depthInProof_2 p n hn c 𝓜.dl))
      (nonZeroDivisors (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)))
    (Rₘ := L) (Sₘ := subringInProof_5) y
  rw [hN, map_zero] at hL
  have hnuImpl : ¬ IsUnit (algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn c)) subringInProof_5 y) := fun hu => by
    have := hu.map (Algebra.norm L)
    rw [hL] at this
    exact not_isUnit_zero this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap (AdjoinRoot (polynomialLocalization
      𝓜 hn c)) subringInProof_5 y})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  let := Ideal.Quotient.field m
  let Ω := AlgebraicClosure (subringInProof_5 ⧸ m)
  let ψ : AdjoinRoot (polynomialLocalization 𝓜 hn c) →+* Ω := (algebraMap (subringInProof_5 ⧸ m) Ω).comp
      ((Ideal.Quotient.mk m).comp (algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn c)) subringInProof_5))
  have hIdealIdentity_3 : ψ y = 0 := by
    change algebraMap (subringInProof_5 ⧸ m) Ω (Ideal.Quotient.mk m (algebraMap (AdjoinRoot (polynomialLocalization 𝓜 hn
        c)) subringInProof_5 y)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.mem_span_singleton_self _)), map_zero]
  let : Algebra (PrimeFieldClosure p) Ω := (ψ.comp (algebraMap (PrimeFieldClosure p) (AdjoinRoot (polynomialLocalization 𝓜 hn
      c)))).toAlgebra
  let commutesRingHom : AdjoinRoot (polynomialLocalization 𝓜 hn c) →ₐ[PrimeFieldClosure p] Ω := { ψ with commutes' := fun r => rfl }
  have logHeightLeFinrank : ∀ P, ev (PrimeFieldClosure p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (ComapIdentitySubmoduleCondition_2 i)) P =
      ψ (algebraMap _ (AdjoinRoot (polynomialLocalization 𝓜 hn c)) (algebraMap _ (Localization.Away
          (depthInProof_2 p n hn c 𝓜.dl)) P)) := fun P => by
    rw [← hTuImpl]
    exact (subfieldIdentity commutesRingHom ComapIdentitySubmoduleCondition_2 P).symm
  have hinj : Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) fun i => WittVector.map ψ (ComapIdentitySubmoduleCondition_2 i))
      := by
    have h1 : Function.Injective (algebraMap (idealMvPowerSeries (PrimeFieldClosure p) fun _ : Fin s => n) (Localization.Away
        (depthInProof_2 p n hn c 𝓜.dl))) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hδ)
    have h2 : Function.Injective (algebraMap (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)) L) :=
      IsLocalization.injective _ le_rfl
    have h3 : Function.Injective ((algebraMap (subringInProof_5 ⧸ m) Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L subringInProof_5))) := RingHom.injective _
    have h4 : ∀ r, ψ (algebraMap _ (AdjoinRoot (polynomialLocalization 𝓜 hn c)) r) = ((algebraMap (subringInProof_5 ⧸ m)
        Ω).comp
        ((Ideal.Quotient.mk m).comp (algebraMap L subringInProof_5))) (algebraMap _ L r) := fun r => by
      simp only [ψ, RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply (Localization.Away (depthInProof_2 p n hn c 𝓜.dl))
          (AdjoinRoot (polynomialLocalization 𝓜 hn c)) subringInProof_5,
        ← IsScalarTower.algebraMap_apply (Localization.Away (depthInProof_2 p n hn c 𝓜.dl)) L subringInProof_5]
    intro P P' logHeightInProof_11
    rw [logHeightLeFinrank, logHeightLeFinrank, h4, h4] at logHeightInProof_11
    exact h1 (h2 (h3 logHeightInProof_11))
  exact hy Ω commutesRingHom hinj hIdealIdentity_3

end Universal

end ExplicitBounds.NumberFieldAbc.GrowthSteps.WittVectorCondition_3
