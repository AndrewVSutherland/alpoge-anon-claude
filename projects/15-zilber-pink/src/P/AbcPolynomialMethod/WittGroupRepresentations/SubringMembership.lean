module
public import P.AbcPolynomialMethod.NullSpaceVanishing.MatrixZMod

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

omit [Fact p.Prime] in
private theorem mvPolynomialMembership_2 {σ : Type} (u : σ → ℤ) (v : σ) {x : ℤ} (h : u v ≤ x) :
    (X v : MvPolynomial σ K) ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F x := by
  change ∀ a ∈ (X v : MvPolynomial σ K).support, Finsupp.weight u a ≤ x
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  simpa [ha, Finsupp.weight_apply, Finsupp.sum_single_index] using h

variable (p K m) in
def aevalIdentity_598 : Pt p (Fin 2) (idealMvPowerSeries K (depInProof_17 (m + 1))) := ![aevalIdentity p (depInProof_17 (m + 1)) K 2, aevalIdentity p (depInProof_17 (m + 1)) K 3]

variable (p K m) in
def subringMembership : Pt p (Fin 2) (idealMvPowerSeries K (depInProof_17 (m + 1))) :=
  ![aevalIdentity p (depInProof_17 (m + 1)) K 0 - aevalIdentity p (depInProof_17 (m + 1)) K 2, aevalIdentity p (depInProof_17 (m + 1)) K 1 - aevalIdentity p (depInProof_17 (m + 1)) K 3]

theorem subEqAddNeg_4 {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {g : ℤ} {a b : WittVector p S} (ha : WittVectorDegrees.AnalyticAtCondition Φ g m a)
    (hb : WittVectorDegrees.AnalyticAtCondition Φ g m b) : WittVectorDegrees.AnalyticAtCondition Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.existsCharZeroIsAlgClosed

theorem depAevalIdentity_5 {T : Finset (Fin 7)} {l : Fin 7} (hl : l ≠ 6) (h : l ∈ T) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p _ K (m + 1) T) 1 m (aevalIdentity p (depInProof_17 (m + 1)) K l) := by
  intro j hj
  have hd : depInProof_17 (m + 1) l = m + 1 := ite_eq_right hl
  simp only [aevalIdentity, WittVector.coeff_mk, show j < depInProof_17 (m + 1) l by omega, ↓reduceDIte]
  exact mvPolynomialMembership_2 _ _ (by simp [depInProof_3, h, hd])

theorem depAevalIdentity_4 {T : Finset (Fin 7)} {l : Fin 7} (h : l ∉ T) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p _ K (m + 1) T) 0 m (aevalIdentity p (depInProof_17 (m + 1)) K l) := by
  intro j _
  by_cases hj : j < depInProof_17 (m + 1) l
  · simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact mvPolynomialMembership_2 _ _ (by simp [depInProof_3, h])
  · simp only [aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact zero_mem _

theorem depUniv_10 {y : Pt p (Fin 7) K} {l : Fin 7} (hl : l ≠ 6) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 _ K (m + 1) Finset.univ y) (-1) m
      (aevalIdentity p (depInProof_17 (m + 1)) K l - Pt.map (C : K →+* idealMvPowerSeries K (depInProof_17 (m + 1))) y l) := by
  intro j hj
  have hd : depInProof_17 (m + 1) l = m + 1 := ite_eq_right hl
  set τ := (algebraicIndependentEqZero (depInProof_17 (m + 1)) K y).toRingHom
  have hC : WittVector.map τ (Pt.map (C : K →+* idealMvPowerSeries K (depInProof_17 (m + 1))) y l) = Pt.map C y l := by
    refine WittVector.ext fun n => ?_
    simp only [Pt.map, WittVector.map_coeff]; exact (algebraicIndependentEqZero _ K y).commutes _
  have h1 : ∀ i ≤ m, (WittVector.map τ (aevalIdentity p _ K l)).coeff i =
      ((Pt.map (C : K →+* idealMvPowerSeries K (depInProof_17 (m + 1))) y + aevalIdentity p (depInProof_17 (m + 1)) K) l).coeff i := fun i hi => by
      rw [WittVector.map_coeff]
      simp only [aevalIdentity, WittVector.coeff_mk, show i < depInProof_17 (m + 1) l by omega, ↓reduceDIte]
      exact depEqCoeff _ _
  have hc : τ ((aevalIdentity p _ K l - Pt.map C y l).coeff j) = (aevalIdentity p (depInProof_17 (m + 1)) K l).coeff j := by
    rw [← WittVector.map_coeff, map_sub, hC]
    refine WittVectorDegrees.wittVectorIffCoeff.mp ?_ j hj
    rw [map_sub, WittVectorDegrees.wittVectorIffCoeff.mpr h1, ← map_sub, Pi.add_apply, add_sub_cancel_left]
  refine AddSubgroup.mem_comap.mpr ?_
  change τ _ ∈ _
  rw [hc]
  simp only [aevalIdentity, WittVector.coeff_mk, show j < depInProof_17 (m + 1) l by omega, ↓reduceDIte]
  exact mvPolynomialMembership_2 _ _ (by simp [depInProof_3, hd])

theorem depUniv_11 (l : Fin 2) : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p _ K (m + 1) Finset.univ) 1 m (aevalIdentity_598 p K m l) := by
  fin_cases l
  exacts [depAevalIdentity_5 (l := 2) (by decide) (Finset.mem_univ _),
    depAevalIdentity_5 (l := 3) (by decide) (Finset.mem_univ _)]

theorem depAevalIdentity_3 {T : Finset (Fin 7)} (h2 : 2 ∉ T) (h3 : 3 ∉ T) (l : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p _ K (m + 1) T) 0 m (aevalIdentity_598 p K m l) := by
  fin_cases l
  exacts [depAevalIdentity_4 (l := 2) h2, depAevalIdentity_4 (l := 3) h3]

theorem depUniv_8 (l : Fin 2) : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p _ K (m + 1) Finset.univ) 1 m (subringMembership p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) :=
    subEqAddNeg_4 (depAevalIdentity_5 (p := p) (K := K) (m := m) ha (Finset.mem_univ a))
      (WittVectorDegrees.AnalyticAtCondition.mono (WittVectorDegrees.monotoneMvPolynomial _) (depAevalIdentity_5 hb (Finset.mem_univ b)) le_rfl)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide), h 1 3 (by decide) (by decide)]

theorem depSubringMembership (l : Fin 2) : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p _ K (m + 1) {4, 5, 6}) 0 m (subringMembership p K m l) := by
  fin_cases l
  exacts [subEqAddNeg_4 (depAevalIdentity_4 (l := 0) (by decide)) (depAevalIdentity_4 (l := 2) (by decide)),
    subEqAddNeg_4 (depAevalIdentity_4 (l := 1) (by decide)) (depAevalIdentity_4 (l := 3) (by decide))]

theorem depUniv_6 {y : Pt p (Fin 7) K} (h0 : y 2 = y 0) (h1 : y 3 = y 1) (l : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_10 _ K (m + 1) Finset.univ y) (-1) m (subringMembership p K m l) := by
  have h (a b : Fin 7) (ha : a ≠ 6) (hb : b ≠ 6) (hab : y b = y a) :
      WittVectorDegrees.AnalyticAtCondition (depInProof_10 _ K (m + 1) Finset.univ y) (-1) m (aevalIdentity p (depInProof_17 (m + 1)) K a - aevalIdentity p _ K b) := by
    have e : aevalIdentity p (depInProof_17 (m + 1)) K a - aevalIdentity p _ K b =
        (aevalIdentity p _ K a - Pt.map C y a) - (aevalIdentity p _ K b - Pt.map C y b) := by
      simp only [Pt.map, hab]; ring
    rw [e]; exact subEqAddNeg_4 (depUniv_10 ha) (depUniv_10 hb)
  fin_cases l
  exacts [h 0 2 (by decide) (by decide) h0, h 1 3 (by decide) (by decide) h1]

theorem subringMembershipMemSubmodule (v : Fin 3) {θ : ℝ} {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} (hI : θ < asIdealEqP p 1 I) :
    ev K _ (subringMembership p K m) (monomial I 1) ∈ submoduleInProof_210 p K m v θ := by
  refine Submodule.mem_iInf _ |>.mpr fun z => ?_
  exact monomialMemSubmoduleDep addBound_93 (depUniv_6 (y := wittVector_2 p K (univToList_2 v z)) rfl rfl) hI

theorem supIdentityEqSupport (A : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    supIdentity p K m A = ∑ I ∈ (isRelPrimeBind p _ K A).support,
      ev K _ (aevalIdentity_598 p K m) (D p K I A) * ev K _ (subringMembership p K m) (monomial I 1) := by
  have e : (![aevalIdentity p (depInProof_17 (m + 1)) K 0, aevalIdentity p (depInProof_17 (m + 1)) K 1] : Pt p (Fin 2) (idealMvPowerSeries K (depInProof_17 (m + 1)))) =
      aevalIdentity_598 p K m + subringMembership p K m := by
    funext l; fin_cases l <;> simp [aevalIdentity_598, subringMembership]
  show ev K _ ![aevalIdentity p (depInProof_17 (m + 1)) K 0, aevalIdentity p (depInProof_17 (m + 1)) K 1] A = _
  rw [e]
  exact aevalIdentity_10 _ _ _ subset_rfl

theorem supIdentityMemSubmodule_3 (v : Fin 3) {γ μ θ N : ℝ} {𝒦 : Submodule K (idealMvPowerSeries K (depInProof_17 (m + 1)))} {P A : idealMvPowerSeries K (depInProof 2 (m + 1))}
    (hP : P ∈ submoduleDep p _ K 1 μ) (hA : A ∈ submoduleDep p _ K 1 γ)
    (hK : ∀ R, R ∈ submoduleDep p _ K 1 (γ + θ) → R ∈ submoduleDep_6 p _ K (valuationLtOne_2 {4, 5, 6}) θ →
      R ∈ submoduleDep p _ K (valuationLtOne_2 {0, 1}) (4 * θ) → supIdentity p K m P * R ∈ 𝒦)
    (hN : μ + γ + θ ≤ N) {Q : idealMvPowerSeries K (depInProof_17 (m + 1))} (hQ : Q ∈ submoduleDep_6 p _ K 1 θ) :
    supIdentity p K m (P * A) * Q ∈ 𝒦 ⊔ (submoduleInProof_210 p K m v (3 * θ) ⊓ submoduleDep_5 p _ K N) := by
  rw [map_mul, mul_assoc, supIdentityEqSupport A, Finset.sum_mul, Finset.mul_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  set d := asIdealEqP p 1 I
  set E := ev K _ (aevalIdentity_598 p K m) (D p K I A)
  set H := ev K _ (subringMembership p K m) (monomial I 1)
  have hD := depMembership I hA
  have hE : E ∈ submoduleDep p _ K 1 (γ - d) := by
    simpa only [univEqOne, Int.cast_one, one_mul] using depMemSubmoduleDep addBound_93 zero_le_one depUniv_11 hD
  have hI1 : (monomial I 1 : idealMvPowerSeries K (depInProof 2 (m + 1))) ∈ submoduleDep p _ K 1 d := depIffSupport.mpr fun a ha => by
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]
  have hH : H ∈ submoduleDep p _ K 1 d := by
    simpa only [univEqOne, Int.cast_one, one_mul] using depMemSubmoduleDep addBound_93 zero_le_one depUniv_8 hI1
  by_cases hI : 3 * θ < d
  ·
    refine Submodule.mem_sup_right ⟨?_, ?_⟩
    · rw [show supIdentity p K m P * (E * H * Q) = H * (supIdentity p K m P * E * Q) by ring]
      exact mulMemSubmodule_11 (subringMembershipMemSubmodule v hI) _
    · exact qMemSubmoduleDep_11 (fun _ => le_rfl) (by linarith)
        (mulMemDep_9 (supIdentityMemSubmoduleDep_2 hP) (mulMemDep_9 (mulMemDep hE hH) hQ))
  ·
    refine Submodule.mem_sup_left (hK _ ?_ ?_ ?_)
    · exact qMemDep_2 (fun _ => le_rfl) (by linarith) (qMemSubmoduleDep_12 (mulMemDep_9 (mulMemDep hE hH) hQ))
    · have := mulMemDep_9 (mulMemDep (depMemSubmoduleDep addBound_93 le_rfl (depAevalIdentity_3 (by decide) (by decide)) hD)
        (depMemSubmoduleDep addBound_93 le_rfl depSubringMembership hI1)) (qMemSubmoduleDep_11 (unfoldLe_3 {4, 5, 6}) le_rfl hQ)
      exact qMemSubmoduleDep_11 (fun _ => le_rfl) (by simp) this
    · have := mulMemDep (mulMemDep (depMemSubmoduleDep (T := {0, 1}) addBound_93 le_rfl (depAevalIdentity_3 (by decide) (by decide)) hD)
        (qMemDep_2 (unfoldLe_3 {0, 1}) le_rfl hH)) (qMemSubmoduleDep_12 (qMemSubmoduleDep_11 (unfoldLe_3 {0, 1}) le_rfl hQ))
      exact qMemDep_2 (fun _ => le_rfl) (by push_cast; linarith) this

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory
