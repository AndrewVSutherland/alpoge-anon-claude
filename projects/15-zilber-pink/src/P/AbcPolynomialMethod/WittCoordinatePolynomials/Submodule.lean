module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import P.AbcPolynomialMethod.GeneralPosition.TightAtom

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

abbrev depInProof (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def sigInProof (v : Fin 3) (e : ℕ) : Pt p (Fin 2) (idealMvPowerSeries K (depInProof 3 (m + 1))) :=
  ![sig v e (aevalIdentity p (depInProof 3 (m + 1)) K) 0, sig v e (aevalIdentity p (depInProof 3 (m + 1)) K) 1]

def succPos : elimInr (depInProof 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def submoduleInProof_101 (s : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 3 (m + 1))) :=
  restrictSupport K {a | s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m}

def submoduleInProof_122 (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  ⨅ I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)), (submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I)).comap
    ((ev K _ (sigInProof p K m v e)).toLinearMap ∘ₗ D p K I)

def submoduleInProof_14 (r : ℕ) (l T s : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  (⨅ i : Fin 2, submoduleDep p _ K (valuationLtOne_2 {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), submoduleInProof_122 p K m v e (T * ((e - 1) * l - s * e))

def submoduleInProof_123 (r : ℕ) (l T s δ : ℝ) : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ submoduleInProof_14 p K m r l T s, ∃ A ∈ submoduleDep p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : idealMvPowerSeries K (depInProof 2 (m + 1))}

theorem submoduleIffSig {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ submoduleInProof_122 p K m v e g ↔
    ∀ I, ev K _ (sigInProof p K m v e) (D p K I P) ∈ submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I) := by
  simp only [submoduleInProof_122, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp,
    Function.comp_apply, AlgHom.toLinearMap_apply]

theorem pMemSubmodule : P ∈ submoduleInProof_14 p K m r l T s ↔ (∀ i : Fin 2, P ∈ submoduleDep p _ K (valuationLtOne_2 {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ submoduleInProof_122 p K m v e (T * ((e - 1) * l - s * e)) := by
  simp only [submoduleInProof_14, Submodule.mem_inf, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem submoduleIffSupport {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} :
    Q ∈ submoduleInProof_101 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem qMemSubmodule {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} (h : Q ∈ submoduleInProof_101 p K m s) (hs : s' ≤ s) :
    Q ∈ submoduleInProof_101 p K m s' :=
  submoduleIffSupport.2 fun a ha => hs.trans (submoduleIffSupport.1 h a ha)

omit [Fact p.Prime] in
private theorem qMemSubmodule_3 (Q : idealMvPowerSeries K (depInProof 3 (m + 1))) (hs : s ≤ 0) : Q ∈ submoduleInProof_101 p K m s :=
  submoduleIffSupport.2 fun _ _ => hs.trans (by positivity)

omit [Fact p.Prime] in
private theorem mulMemSubmodule_9 {Q R : idealMvPowerSeries K (depInProof 3 (m + 1))} (h : Q ∈ submoduleInProof_101 p K m s)
    (h' : R ∈ submoduleInProof_101 p K m s') : Q * R ∈ submoduleInProof_101 p K m (s + s') := by
  refine submoduleIffSupport.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := supportEqAdd ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (submoduleIffSupport.1 h b hb) (submoduleIffSupport.1 h' c hc)

private theorem depBound {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : idealMvPowerSeries K dep}
    (h : Q ∈ submoduleDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 h a ha).trans hγ

private theorem depMembership_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} :
    (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

private theorem valueNonneg_32 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) : 0 ≤ asIdealEqP p 1 a :=
  degreeNonneg (fun _ => by norm_num) a

private theorem pMemSubmodule_8 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleInProof_122 p K m v e g)
    (hg : g' ≤ g) : P ∈ submoduleInProof_122 p K m v e g' :=
  submoduleIffSig.2 fun I => qMemSubmodule (submoduleIffSig.1 h I) (sub_le_sub_right hg _)

private theorem pMemSubmodule_6 (v : Fin 3) (e : ℕ) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    P ∈ submoduleInProof_122 p K m v e 0 :=
  submoduleIffSig.2 fun I => qMemSubmodule_3 _ (sub_nonpos.2 (mul_nonneg (by positivity)
    (valueNonneg_32 I)))

theorem mulMemSubmodule_18 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ submoduleInProof_122 p K m v e g)
    (h' : P' ∈ submoduleInProof_122 p K m v e g') : P * P' ∈ submoduleInProof_122 p K m v e (g + g') := by
  classical
  refine submoduleIffSig.2 fun I => ?_
  rw [mulEqHasAntidiagonal, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [map_mul]
  refine qMemSubmodule (mulMemSubmodule_9 (submoduleIffSig.1 h q.1) (submoduleIffSig.1 h' q.2)) (le_of_eq ?_)
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, mLeAdd]
  ring

theorem submoduleMembership_31 {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ submoduleInProof_122 p K m v e g)
    (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) : D p K I P ∈ submoduleInProof_122 p K m v e (g - (e + m + 1) * asIdealEqP p 1 I) := by
  classical
  refine submoduleIffSig.2 fun J => ?_
  have hJI : D p K J (D p K I P) = (D p K J * D p K I) P := rfl
  rw [hJI, mulEqDepIdentity, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (qMemSubmodule (submoduleIffSig.1 h L) (le_of_eq ?_))
  have htwImpl : mapDomainEqDegree p (J + I) = mapDomainEqDegree p J + mapDomainEqDegree p I :=
    funext fun i => by simp only [mapDomainEqDegree, Pi.add_apply, map_add]
  have hdegImpl : asIdealEqP p 1 L = asIdealEqP p 1 (J + I) := by
    rw [depIdentity, depIdentity 1 (J + I), (Set.Finite.mem_toFinset _).1 hL, htwImpl]
  rw [hdegImpl, mLeAdd]
  ring

theorem addMemSubmodule_7 : (1 : idealMvPowerSeries K (depInProof 2 (m + 1))) ∈ submoduleInProof_14 p K m r l 0 s := by
  refine pMemSubmodule.2 ⟨fun _ => depBound depMembership_2 (by simp), fun v e _ _ => ?_⟩
  rw [zero_mul]; exact pMemSubmodule_6 v e 1

theorem mulMemSubmodule_24 (h : P ∈ submoduleInProof_14 p K m r l T s) (h' : P' ∈ submoduleInProof_14 p K m r l T' s) :
    P * P' ∈ submoduleInProof_14 p K m r l (T + T') s := by
  obtain ⟨hd, hvImpl⟩ := pMemSubmodule.1 h
  obtain ⟨hd', hv'⟩ := pMemSubmodule.1 h'
  refine pMemSubmodule.2 ⟨fun i => ?_, fun v e h1 h2 => ?_⟩
  · rw [add_mul]; exact mulMemDep (hd i) (hd' i)
  · rw [add_mul]; exact mulMemSubmodule_18 (hvImpl v e h1 h2) (hv' v e h1 h2)

theorem submoduleMembership_23 (h : P ∈ submoduleInProof_14 p K m r l T s) {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))}
    (hI : 2 * (m + 1) * asIdealEqP p 1 I ≤ T) : D p K I P ∈ submoduleInProof_14 p K m r l T (s + 1) := by
  obtain ⟨hd, hvImpl⟩ := pMemSubmodule.1 h
  have hd0Impl := valueNonneg_32 (p := p) I
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hT0Impl : 0 ≤ T := le_trans (mul_nonneg (by positivity) hd0Impl) hI
  refine pMemSubmodule.2 ⟨fun i => depBound (depMembership I (hd i)) ?_, fun v e h1 h2 =>
    pMemSubmodule_8 (submoduleMembership_31 (hvImpl v e h1 h2) I) ?_⟩
  · have : 0 ≤ asIdealEqP p (valuationLtOne_2 {i}) I := degreeNonneg (fun _ => by unfold valuationLtOne_2; split_ifs <;> norm_num) I
    nlinarith
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    have he0 : (0 : ℝ) ≤ e := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hI) he0, mul_nonneg (mul_nonneg hd0Impl (sub_nonneg.2 he)) hm0,
      mul_nonneg hd0Impl (sub_nonneg.2 he), mul_nonneg (mul_nonneg hd0Impl he0) hm0]

theorem submoduleBound_33 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    submoduleInProof_14 p K m r l T' s ≤ submoduleInProof_14 p K m r l T (s + 1) := by
  intro Q hQ
  obtain ⟨hMvPolynomialIdentity_8, hValuationLtOne_3⟩ := pMemSubmodule.1 hQ
  refine pMemSubmodule.2 ⟨fun i => depBound (hMvPolynomialIdentity_8 i) ?_, fun v e h1 h2 => pMemSubmodule_8 (hValuationLtOne_3 v e h1 h2) ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hT (add_nonneg hl hs)]
  · have he : (1 : ℝ) ≤ e := Nat.one_le_cast.2 h1
    nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.2 he),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hT) hs) (by linarith : (0 : ℝ) ≤ e)]

private theorem addIdentity_1135 (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    asIdealEqP p 1 a = asIdealEqP p (valuationLtOne_2 {0}) a + asIdealEqP p (valuationLtOne_2 {1}) a := by
  simp [depIdentity, Fin.sum_univ_two, valuationLtOne_2]

theorem submoduleLeAdd : submoduleInProof_14 p K m r l T s ≤ submoduleDep p _ K 1 (2 * (T * (l + s))) := by
  intro Q hQ
  have hd := (pMemSubmodule.1 hQ).1
  refine depIffSupport.2 fun a ha => ?_
  have h0 := depIffSupport.1 (hd 0) a ha
  have h1 := depIffSupport.1 (hd 1) a ha
  rw [addIdentity_1135 a]
  linarith

variable (p m) in
private def depInProof_41 (v : elimInr (depInProof 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) (if t = 1 then 0 else σ) m
      (aevalIdentity p (depInProof 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depInProof 3 (m + 1) t := Nat.lt_succ_of_le hj
  have hc : (aevalIdentity p (depInProof 3 (m + 1)) K t).coeff j = X (⟨(t, j), hj'⟩ : elimInr (depInProof 3 (m + 1))) := by
    simp [aevalIdentity, hj]
    rfl
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depInProof_41 p m ⟨(t, j), hj'⟩ := by
    by_cases ht : t = 1 <;> simp [depInProof_41, ht]
  rw [hc, hw]
  exact WittVectorDegrees.mvPolynomialMembership_2 _ _

private theorem univSig (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) σ m (sigInProof p K m v e i) := by
  have h0 : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) σ m (aevalIdentity p (depInProof 3 (m + 1)) K 0) :=
    (univGt σ 0).of_eqImpl (by simp)
  have h1 : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) 0 m (aevalIdentity p (depInProof 3 (m + 1)) K 1) :=
    (univGt σ 1).of_eqImpl (by simp)
  have h2 : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) σ m (aevalIdentity p (depInProof 3 (m + 1)) K 2) :=
    (univGt σ 2).of_eqImpl (by simp)
  have hw : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) σ m
      (aevalIdentity p (depInProof 3 (m + 1)) K 1 ^ e * aevalIdentity p (depInProof 3 (m + 1)) K 2) :=
    ((h1.pow e).mul h2).of_eqImpl (by ring)
  have hd : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v) σ m
      (aevalIdentity p (depInProof 3 (m + 1)) K 1 ^ e * aevalIdentity p (depInProof 3 (m + 1)) K 2 -
        aevalIdentity p (depInProof 3 (m + 1)) K 0) := by
    rw [sub_eq_add_neg]
    exact hw.add h0.existsCharZeroIsAlgClosed
  fin_cases v <;> fin_cases i <;> simp [sigInProof, sig] <;> first | exact hw | exact h0 | exact hd

private theorem finsuppEqSum_12 {v : Fin 3} {e : ℕ} {a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} {c : K}
    {b : ProjectiveVarietiesCondition (depInProof 3 (m + 1))} (hb : b ∈ (ev K _ (sigInProof p K m v e) (monomial a c)).support) :
    Finsupp.weight (depInProof_41 p m) b = ∑ i, (mapDomainEqDegree p a i : ℤ) := by
  have key : ∀ σ : ℤ, Finsupp.weight (fun v => σ * depInProof_41 p m v) b ≤ σ * ∑ i, (mapDomainEqDegree p a i : ℤ) := by
    intro σ
    refine WittVectorDegrees.mvPolynomialIffSupport.1 (depMembership_7 (Q := monomial a c) (WittVectorDegrees.mvPolynomialInProof_14 K fun v => σ * depInProof_41 p m v)
      (WittVectorDegrees.monotoneMvPolynomial _) (fun c => ?_) (z := sigInProof p K m v e) (g := fun _ => σ)
      (fun i j hj => univSig σ v e i j (Nat.le_of_lt_succ hj)) ?_) b hb
    · rw [MvPolynomial.algebraMap_eq]
      exact WittVectorDegrees.mvPolynomialMembership _ c
    · intro a' ha'
      obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha')
      exact le_of_eq (Finset.mul_sum _ _ _).symm
  have hlinImpl : ∀ σ : ℤ, Finsupp.weight (fun v => σ * depInProof_41 p m v) b =
      σ * Finsupp.weight (depInProof_41 p m) b := by
    intro σ
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 := key 1
  have h2 := key (-1)
  rw [hlinImpl] at h1 h2
  linarith

private theorem finsuppIdentity_32 {v : Fin 3} {e : ℕ} {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))}
    {b : ProjectiveVarietiesCondition (depInProof 3 (m + 1))} (hb : b ∈ (ev K _ (sigInProof p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, asIdealEqP p 1 a =
      (Finsupp.weight (depInProof_41 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + asIdealEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, addBoundCls⟩ := addIdentity_12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_12 hb', depIdentity, depIdentity 1 I, addBoundCls]
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.one_apply, one_mul, depInProof]
  push_cast
  ring

private theorem pMemSubmodule_5 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ submoduleInProof_122 p K m v e g)
    (hP : ∀ a ∈ P.support, asIdealEqP p 1 a = γ) (hP' : ∀ a ∈ P'.support, asIdealEqP p 1 a ≠ γ) :
    P ∈ submoduleInProof_122 p K m v e g := by
  refine submoduleIffSig.2 fun I => submoduleIffSupport.2 fun b hb => ?_
  refine submoduleIffSupport.1 (submoduleIffSig.1 h I) b ?_
  have h0 : (ev K _ (sigInProof p K m v e) (D p K I P')).coeff b = 0 := by
    by_contra hNeInProof
    obtain ⟨a', ha', e'⟩ := finsuppIdentity_32 (mem_support_iff.2 hNeInProof)
    obtain ⟨a, ha, e⟩ := finsuppIdentity_32 hb
    exact hP' a' ha' (e'.trans (e.symm.trans (hP a ha)))
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0,
    add_zero]
  exact mem_support_iff.1 hb

theorem submoduleDistinct (h : P ∈ submoduleInProof_14 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ submoduleInProof_14 p K m r l T s ∧ P₁ ∈ submoduleDep_2 p _ K 1 γ := by
  classical
  obtain ⟨a₀, ha₀⟩ := ne_zero_iff.1 h0
  set P₁ := weightedHomogeneousComponent
    (fun v : elimInr (depInProof 2 (m + 1)) => (1 : Fin 2 → ℝ) v.1.1 * natDegreeBound p v) (asIdealEqP p 1 a₀) P
  have c1 : ∀ a, asIdealEqP p 1 a = asIdealEqP p 1 a₀ → P₁.coeff a = P.coeff a := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_left ha)
  have c2 : ∀ a, asIdealEqP p 1 a ≠ asIdealEqP p 1 a₀ → P₁.coeff a = 0 := fun a ha =>
    (coeff_weightedHomogeneousComponent _ _ _).trans (ite_eq_right ha)
  have s1 : ∀ a ∈ P₁.support, asIdealEqP p 1 a = asIdealEqP p 1 a₀ ∧ a ∈ P.support := by
    intro a ha
    have hNeInProof := mem_support_iff.1 ha
    by_cases hd : asIdealEqP p 1 a = asIdealEqP p 1 a₀
    · exact ⟨hd, mem_support_iff.2 (c1 a hd ▸ hNeInProof)⟩
    · exact absurd (c2 a hd) hNeInProof
  have s2 : ∀ a ∈ (P - P₁).support, asIdealEqP p 1 a ≠ asIdealEqP p 1 a₀ := by
    intro a ha hd
    rw [mem_support_iff, MvPolynomial.coeff_sub, c1 a hd, sub_self] at ha
    exact ha rfl
  obtain ⟨hd, hvImpl⟩ := pMemSubmodule.1 h
  have hsum : P₁ + (P - P₁) = P := by ring
  refine ⟨P₁, asIdealEqP p 1 a₀, ne_zero_iff.2 ⟨a₀, by rwa [c1 a₀ rfl]⟩, pMemSubmodule.2 ⟨fun i =>
    depIffSupport.2 fun a ha => depIffSupport.1 (hd i) a (s1 a ha).2, fun v e h1 h2 =>
    pMemSubmodule_5 (by rw [hsum]; exact hvImpl v e h1 h2) (fun a ha => (s1 a ha).1) s2⟩,
    depIffSupport_2.2 fun a ha => (s1 a ha).1⟩

theorem mulMemSubmodule_25 (h : P ∈ submoduleInProof_123 p K m r l T s δ) (h' : P' ∈ submoduleInProof_123 p K m r l T' s δ') :
    P * P' ∈ submoduleInProof_123 p K m r l (T + T') s (δ + δ') := by
  have hmem := Submodule.mul_mem_mul h h'
  rw [submoduleInProof_123, submoduleInProof_123, Submodule.span_mul_span] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨_, ⟨P₁, h₁, A₁, hA₁, rfl⟩, _, ⟨P₂, h₂, A₂, hA₂, rfl⟩, rfl⟩
  exact ⟨P₁ * P₂, mulMemSubmodule_24 h₁ h₂, A₁ * A₂, mulMemDep hA₁ hA₂, by ring⟩

theorem powMemSubmodule_8 (h : P ∈ submoduleInProof_123 p K m r l T s δ) (k : ℕ) :
    P ^ k ∈ submoduleInProof_123 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, addMemSubmodule_7, 1, depMembership_2, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul, add_one_mul]
    exact mulMemSubmodule_25 ih h

theorem submoduleBound_40 (h : submoduleInProof_14 p K m r l T s ≤ submoduleInProof_14 p K m r l T' s') (hδ : δ ≤ δ') :
    submoduleInProof_123 p K m r l T s δ ≤ submoduleInProof_123 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨P₁, h₁, A, hA, rfl⟩
  exact ⟨P₁, h h₁, A, depBound hA hδ, rfl⟩

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
