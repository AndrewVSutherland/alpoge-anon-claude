module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def prodGt (I : ProjectiveVarietiesCondition dep) : DualSubmoduleDepCarrier p dep K N := (lcoeff K I).comp (submoduleDep_5 p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem prodGtEqDep (I : ProjectiveVarietiesCondition dep) (Q : submoduleDep_5 p dep K N) : prodGt p K N I Q = (Q : idealMvPowerSeries K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem valueEqZero_797 {M : Submodule K (idealMvPowerSeries K dep)} {φ : DualSubmoduleDepCarrier p dep K N} :
    φ ∈ natDegreeEqPolynomial p dep K N M ↔ ∀ Q : submoduleDep_5 p dep K N, (Q : idealMvPowerSeries K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomialMemDep_5 {I : ProjectiveVarietiesCondition dep} (hI : asIdealEqP p 1 I < N) :
    (monomial I 1 : idealMvPowerSeries K dep) ∈ submoduleDep_5 p dep K N := by
  simp [submoduleDep_6, hI]

omit [DecidableEq ι] in
theorem depStrictBound (N : ℝ) : {I : ProjectiveVarietiesCondition dep | asIdealEqP p 1 I < N}.Finite :=
  (depBound_4 (p := p) N).subset (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem basisRestrictSupportEqMonomial_3 (s : Set (ProjectiveVarietiesCondition dep)) (J : s) :
    ((basisRestrictSupport K s J : restrictSupport K s) : idealMvPowerSeries K dep) = monomial J.1 1 := by
  classical
  rw [← Module.Basis.repr_symm_single_one, basisRestrictSupport]
  ext m
  change (AddMonoidAlgebra.ofCoeff ((Finsupp.supportedEquivFinsupp (M := K) (R := K) s).symm
    (Finsupp.single J 1) : ProjectiveVarietiesCondition dep →₀ K)).coeff m = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rw [coeff_monomial, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem sumIdentity_274 (φ : DualSubmoduleDepCarrier p dep K N) :
    φ = ∑ I ∈ (depStrictBound (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomialMemDep_5 ((depStrictBound N).mem_toFinset.1 I.2)⟩ •
        prodGt p K N I.1 := by
  classical
  let b : Module.Basis {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N} K (submoduleDep_5 p dep K N) :=
    basisRestrictSupport K _
  refine b.ext fun J => ?_
  have hJImpl : b J = ⟨monomial J.1 1, monomialMemDep_5 J.2⟩ :=
    Subtype.ext (basisRestrictSupportEqMonomial_3 _ J)
  rw [hJImpl]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⟨J.1, (depStrictBound N).mem_toFinset.2 J.2⟩
    (Finset.mem_attach _ _)]
  · simp [prodGtEqDep]
  · intro I _ hI
    simp [prodGtEqDep, coeff_monomial, show ¬(J : ProjectiveVarietiesCondition dep) = I.1 from fun h => hI (Subtype.ext h.symm)]

omit [DecidableEq ι] in
theorem depEqSubmodule (U : Set (ProjectiveVarietiesCondition dep)) :
    natDegreeEqPolynomial p dep K N (restrictSupport K U) = Submodule.span K (prodGt p K N '' Uᶜ) := by
  refine le_antisymm (fun φ hφ => ?_) (Submodule.span_le.2 ?_)
  · rw [sumIdentity_274 φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · simp [valueEqZero_797.1 hφ ⟨monomial I.1 1, monomialMemDep_5 ((depStrictBound N).mem_toFinset.1 I.2)⟩
        ((monomial_mem_restrictSupport K).2 (Or.inl hI))]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rintro _ ⟨I, hI, rfl⟩
    exact valueEqZero_797.2 fun Q hQ => not_not.1 fun h => hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem depEqBot : natDegreeEqPolynomial p dep K N (submoduleDep_6 p dep K 1 N) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hφ => LinearMap.ext fun Q => valueEqZero_797.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem depEqTop : natDegreeEqPolynomial p dep K N (submoduleDep_3 p dep K 1 N) = ⊤ := by
  refine eq_top_iff.2 fun _ _ => valueEqZero_797.2 fun Q hQ => ?_
  have h0 : (Q : idealMvPowerSeries K dep) = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
    fun a ha => not_le.2 (depIffSupport_4.1 Q.2 a ha) (depIffSupport_3.1 hQ a ha)
  rw [show Q = 0 from Submodule.coe_eq_zero.1 h0, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem depIdentity_28 {u u' : Module.End K (submoduleDep_5 p dep K N)} {g : idealMvPowerSeries K dep →ₗ[K] idealMvPowerSeries K dep}
    (hu : ∀ Q, (u Q : idealMvPowerSeries K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q)
    (M : Submodule K (idealMvPowerSeries K dep)) :
    (natDegreeEqPolynomial p dep K N M).map u.dualMap = natDegreeEqPolynomial p dep K N (M.comap g) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ hφ => Submodule.mem_comap.2 <|
    valueEqZero_797.2 fun Q hQ => valueEqZero_797.1 hφ (u Q) (by rwa [hu])) fun ψ hψ => ?_
  refine ⟨ψ.comp u', valueEqZero_797.2 fun Q hQ => valueEqZero_797.1 hψ _ ?_,
    LinearMap.ext fun Q => congrArg ψ (h' Q)⟩
  rwa [Submodule.mem_comap, ← hu, h]

def mapDomainInProof (p : ℕ) (a : ProjectiveVarietiesCondition dep) : ι → ℕ := mapDomainEqDegree p (a.mapDomain evalEqZero_8)

variable (p dep) in
def depInProof_15 (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem depIdentity_19 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : asIdealEqP p ω a = depInProof_15 p dep ω (mapDomainEqDegree p a) := depIdentity ω a

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomainDep (a : ProjectiveVarietiesCondition dep) : (a.mapDomain (evalEqZero_8 (dep := dep))).mapDomain evalEqZero_8 = a := by
  rw [← Finsupp.mapDomain_comp, show (evalEqZero_8 ∘ evalEqZero_8 : elimInr dep → elimInr dep) = id from funext vIdentity_10,
    Finsupp.mapDomain_id]

theorem depIdentity_30 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) : finsuppWeight p ω a = depInProof_15 p dep ω (mapDomainInProof p a) :=
  (congrArg (finsuppWeight p ω) (mapDomainDep a)).symm.trans
    ((mapDomainIdentity_2 ω _).trans (depIdentity_19 ω _))

omit [Fact p.Prime] [Fintype ι] in
theorem addIdentity_15 (a b : ProjectiveVarietiesCondition dep) : mapDomainEqDegree p (a + b) = mapDomainEqDegree p a + mapDomainEqDegree p b :=
  funext fun _ => map_add (Finsupp.weight _) a b

omit [Fact p.Prime] [Fintype ι] in
theorem depEqZero : mapDomainEqDegree p (0 : ProjectiveVarietiesCondition dep) = 0 := funext fun _ => map_zero (Finsupp.weight _)

omit [Fact p.Prime] [Fintype ι] in
theorem finsuppEqSingle (v : elimInr dep) (s : ℕ) :
    mapDomainEqDegree p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  simp only [mapDomainEqDegree, Finsupp.weight_single, Pi.single_apply, eq_comm (a := l), smul_eq_mul]
  split_ifs <;> ring

omit [Fact p.Prime] [Fintype ι] in
theorem mapDomainIdentity_3 (a b : ProjectiveVarietiesCondition dep) : mapDomainInProof p (a + b) = mapDomainInProof p a + mapDomainInProof p b := by
  simp only [mapDomainInProof, Finsupp.mapDomain_add, addIdentity_15]

omit [Fact p.Prime] [Fintype ι] in
theorem mapDomainEqZero : mapDomainInProof p (0 : ProjectiveVarietiesCondition dep) = 0 := by
  simp only [mapDomainInProof, Finsupp.mapDomain_zero, depEqZero]

omit [Fact p.Prime] [Fintype ι] in
theorem mapDomainEqSingle (v : elimInr dep) (s : ℕ) :
    mapDomainInProof p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (evalEqZero_8 v).1.2 * s) :=
  (congrArg (mapDomainEqDegree p) (Finsupp.mapDomain_single (f := evalEqZero_8))).trans (finsuppEqSingle _ _)

omit [DecidableEq ι] in
theorem depStrictBound_2 (N : ℝ) : {a : ProjectiveVarietiesCondition dep | finsuppWeight p 1 a < N}.Finite := by
  have hinj : Function.Injective (Finsupp.mapDomain (evalEqZero_8 (dep := dep)) : ProjectiveVarietiesCondition dep → ProjectiveVarietiesCondition dep) :=
    Function.LeftInverse.injective (g := Finsupp.mapDomain evalEqZero_8) mapDomainDep
  refine ((depStrictBound (p := p) (dep := dep) N).preimage hinj.injOn).subset fun a ha => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ← mapDomainIdentity_2, mapDomainDep]
  exact ha

omit [DecidableEq ι] in
theorem depInProof_83 (N : ℝ) : Module.Finite K (submoduleDep_13 p dep K 1 N) := by
  rw [submoduleDep_13, restrictSupport_eq_span]
  exact Module.Finite.span_of_finite K ((depStrictBound_2 N).image _)

theorem finrankIdentity_38 (N : ℝ) :
    Module.finrank K (submoduleDep_13 p dep K 1 N) = Module.finrank K (DualSubmoduleDepCarrier p dep K N) := by
  rw [finrankEqDep_2]
  exact (Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)).trans (Nat.card_coe_set_eq _)

theorem linearMapEqDep (π : idealMvPowerSeries K dep →ₗ[K] DualSubmoduleDepCarrier p dep K N) (hlt : (submoduleDep_13 p dep K 1 N).map π = ⊤)
    (hgeImpl : (submoduleDep_9 p dep K 1 N).map π = ⊥) : LinearMap.ker π = submoduleDep_9 p dep K 1 N := by
  classical
  have := depInProof_83 (p := p) (dep := dep) (K := K) N
  have hle : submoduleDep_9 p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 hgeImpl
  have hinj : Function.Injective (π.domRestrict (submoduleDep_13 p dep K 1 N)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrankIdentity_38 N)).2 <|
      LinearMap.range_eq_top.1 (by rw [LinearMap.range_domRestrict, hlt])
  have hdis : submoduleDep_13 p dep K 1 N ⊓ LinearMap.ker π = ⊥ := (Submodule.eq_bot_iff _).2 fun φ hφ =>
    congrArg Subtype.val (hinj (a₁ := ⟨φ, (Submodule.mem_inf.1 hφ).1⟩) (a₂ := 0)
      (by simpa using (Submodule.mem_inf.1 hφ).2))
  have htop : submoduleDep_9 p dep K 1 N ⊔ submoduleDep_13 p dep K 1 N = ⊤ := eq_top_iff.2 fun Q _ => by
    rw [Q.as_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases lt_or_ge (finsuppWeight p 1 a) N with ha | ha
    · exact Submodule.mem_sup_right (by simp [submoduleDep_13, ha])
    · exact Submodule.mem_sup_left (by simp [submoduleDep_9, ha])
  rw [← top_inf_eq (LinearMap.ker π), ← htop, sup_inf_assoc_of_le _ hle, hdis, sup_bot_eq]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
