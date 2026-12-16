module
public import P.FixedDegreeWittMethod.WittCoordinateIdeals.HomOfLE

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps.PrimeCharPCondition_7
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary Arithmetic.WittVectorMethod.BlowupSubstitution Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.WittVectorMethod.Core (rowInProof)
open Fintype (card)

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def elimCoeff_2 {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : Pt p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0

def denInProof (K σ : Type) [Field K] (r' r : ℕ) :
    Pt p (σ ⊕ Fin r) (idealMvPowerSeries K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => aevalIdentity p _ K (.inl l)

def wittVector_54 (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (idealMvPowerSeries K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => aevalIdentity p _ K (.inr la)

def elimCoeffDen (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ Fin r))
    (I : ProjectiveVarietiesCondition fun _ : Fin r' ⊕ Fin r => m + 1) :
    idealMvPowerSeries K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (natDegreeNeEval p m (elimCoeff_2 (denInProof (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
    (zMemRange p m w (shift p m (denInProof K σ r' r) Q))).coeff I

lemma elimInProof_42 {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ Fin r)) (I : ProjectiveVarietiesCondition fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : Pt p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (elimCoeffDen (p := p) (m := m) K σ r' r w Q I) =
      (natDegreeNeEval p m (elimCoeff_2 x ν) (zMemRange p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((aevalIdentity p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (aevalIdentity p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : elimInr fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depEqCoeff (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (elimCoeff_2 (denInProof (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) l k)) =
      elimCoeff_2 x ν := by
    funext l k
    rcases k with a | k
    · simp only [elimCoeff_2, Sum.elim_inl, denInProof, wittVector_54, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [elimCoeff_2, Sum.elim_inr, denInProof, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (Pt.map (φ : _ →+* Ω) (denInProof (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine shiftIdentity_4 (fun l j hj => ?_) Q
    simp only [Pt.map, denInProof, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (elimCoeffDen (p := p) (m := m) K σ r' r w Q I) =
      ((natDegreeNeEval p m (elimCoeff_2 (denInProof (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
        (zMemRange p m w (shift p m (denInProof K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, mvPolynomialIdentity_28, coeffMapCoeffWeightedHomogeneousEq, shiftEqAlgebraMap φ, hshift, hcols]

lemma fMemDep {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : idealMvPowerSeries K dep} (hf : f ∈ submoduleDep p dep K 1 γ) : f ∈ submoduleDep p dep K 1 γ' := by
  rw [depIffSupport] at hf ⊢
  exact fun a ha => (hf a ha).trans h

omit [Fact p.Prime] in
lemma valueNonneg_32 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    0 ≤ asIdealEqP p (1 : ι → ℝ) a := by
  rw [asIdealEqP, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, natDegreeBound, nsmul_eq_mul]
    positivity

lemma depMembership_2 {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 0 := by
  rw [depIffSupport]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : idealMvPowerSeries K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [asIdealEqP]

lemma powMemDep_4 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : idealMvPowerSeries K dep}
    (hf : f ∈ submoduleDep p dep K 1 γ) (n : ℕ) : f ^ n ∈ submoduleDep p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using depMembership_2
  | succ n ih =>
    rw [pow_succ]
    have := mulMemDep ih hf
    convert this using 2
    push_cast
    ring

lemma addMemPow_2 {ι K : Type} [CommRing K] (v : elimInr fun _ : ι => m + 1)
    (hvImpl : v.1.2 = 0) : (X v : idealMvPowerSeries K fun _ : ι => m + 1) ∈ submoduleDep p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [depIffSupport]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, natDegreeBound, hvImpl,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl

lemma coeffMemDep {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : idealMvPowerSeries (idealMvPowerSeries K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ submoduleDep p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ submoduleDep p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ submoduleDep p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulMemDep (hF _) (hG _)

lemma depMembership_27 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : idealMvPowerSeries (idealMvPowerSeries K dep) fun _ : κ => m + 1).coeff b ∈ submoduleDep p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact depMembership_2
  · exact Submodule.zero_mem _

lemma coeffMemDep_2 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : idealMvPowerSeries (idealMvPowerSeries K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ submoduleDep p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ submoduleDep p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using depMembership_27 (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := coeffMemDep ih hF b
    convert this using 2
    push_cast
    ring

lemma coeffMemDep_3 {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → idealMvPowerSeries (idealMvPowerSeries K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ submoduleDep p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ submoduleDep p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_27 (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeffMemDep (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma denInProof_5 {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : idealMvPowerSeries K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ submoduleDep p _ K 1 γ) :
    ev K _ (denInProof (p := p) (m := m) K σ r' r) f ∈ submoduleDep p _ K 1 γ := by
  let φ : (elimInr fun _ : σ ⊕ Fin r => m + 1) →
      elimInr fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (denInProof (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (denInProof (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.depEqCoeff, rename_X]
      simp only [denInProof, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, depIffSupport]
  rw [depIffSupport] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [asIdealEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

lemma coeffMemMvPolynomial {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : idealMvPowerSeries K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, mapDomainEqDegree p b l ≤ (d + 1) * p ^ m)
    (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.D p K a Q ∈
      submoduleDep p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - asIdealEqP p 1 a) := by
  rw [depIffSupport]
  intro c hc
  obtain ⟨b, hb, htwImpl⟩ := addIdentity_12 hc
  rw [depIdentity, depIdentity]
  have hsum : ∑ i, mapDomainEqDegree p b i = ∑ i, mapDomainEqDegree p c i + ∑ i, mapDomainEqDegree p a i := by
    rw [htwImpl]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, mapDomainEqDegree p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (mapDomainEqDegree p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, mapDomainEqDegree p c i : ℕ) : ℝ) + ((∑ i, mapDomainEqDegree p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith

lemma aevalIdentityMemPow {ι K : Type} [Field K] (i : ι) :
    (aevalIdentity p (fun _ : ι => m + 1) K i).coeff 0 ∈ submoduleDep p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (aevalIdentity p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity, WittVector.coeff_mk]
  rw [this]
  exact addMemPow_2 _ rfl

lemma elimCoeffDen_4 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    elimCoeff_2 (denInProof (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) l k ∈
      submoduleDep p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := mulMemDep (aevalIdentityMemPow (p := p) (m := m) (K := K) (Sum.inl l))
      (aevalIdentityMemPow (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine fMemDep (le_of_eq ?_) this
    ring
  · simp only [elimCoeff_2, Sum.elim_inr]
    split_ifs
    · refine fMemDep ?_ (aevalIdentityMemPow (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma depMembership_24 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : idealMvPowerSeries K dep}
    (hc : c ∈ submoduleDep p dep K 1 γ) (w : elimInr fun _ : κ => m + 1) (b : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    (C c * X w : idealMvPowerSeries (idealMvPowerSeries K dep) fun _ : κ => m + 1).coeff b ∈ submoduleDep p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _

lemma elimCoeffDen_2 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : elimInr fun _ : σ ⊕ Fin r => m + 1) (b : ProjectiveVarietiesCondition fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (elimCoeff_2 (denInProof (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : idealMvPowerSeries _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      submoduleDep p _ K 1 (2 * natDegreeBound p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => depMembership_24 ?_ _ _
  refine fMemDep (le_of_eq ?_) (powMemDep_4 (elimCoeffDen_4 v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

lemma elimCoeffDen_3 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : idealMvPowerSeries (idealMvPowerSeries K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ submoduleDep p _ K 1 (θ - asIdealEqP p 1 a)) (hdegImpl : ∀ a ∈ F.support, asIdealEqP p 1 a ≤ θ)
    (I : ProjectiveVarietiesCondition fun _ : Fin r' ⊕ Fin r => m + 1) :
    (natDegreeNeEval p m (elimCoeff_2 (denInProof (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
      F).coeff I ∈
      submoduleDep p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [natDegreeNeEval, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprodImpl := coeffMemDep_3 (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * natDegreeBound p v))
    (fun v _ => coeffMemDep_2 (elimCoeffDen_2 (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : idealMvPowerSeries _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      submoduleDep p _ K 1 (θ - asIdealEqP p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := coeffMemDep hC hprodImpl I
  refine fMemDep ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * natDegreeBound p v) = 2 * asIdealEqP p 1 a := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := hdegImpl a ha
  linarith

lemma cardShift {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, mapDomainEqDegree p a l ≤ (D + 1) * p ^ m)
    (I : ProjectiveVarietiesCondition fun _ : Fin r' ⊕ Fin r => m + 1) :
    elimCoeffDen (p := p) (m := m) K σ r' r w Q I ∈
      submoduleDep p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have hValuePos_26 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (zMemRange p m w (shift p m (denInProof (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      submoduleDep p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - asIdealEqP p 1 a) := by
    intro a
    rw [zMemRange, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [mvPolynomialEqCoeff_2]
      exact denInProof_5 (coeffMemMvPolynomial D Q hQ a)
    · exact Submodule.zero_mem _
  have hdegImpl : ∀ a ∈ (zMemRange p m w (shift p m (denInProof (p := p) (m := m) K σ r' r) Q)).support,
      asIdealEqP p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have hNeInProof := mem_support_iff.mp ha
    have h := hF a
    rw [depIffSupport] at h
    obtain ⟨c, hc⟩ : ((zMemRange p m w (shift p m (denInProof (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hNeInProof (support_eq_empty.mp h)
    have := h c hc
    have := valueNonneg_32 (p := p) c
    linarith
  refine fMemDep ?_ (elimCoeffDen_3 _ hF hdegImpl I)
  push_cast
  push_cast at hValuePos_26
  linarith

lemma linearMapInProof {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : idealMvPowerSeries S fun _ : ι => m + 1) :
    natDegreeNeEval p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : natDegreeNeEval p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [natDegreeNeEval, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl

lemma elimCoeffNeZero (hInv : PrimeCharPCondition_13) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : MatrixCoeffCarrier K (m + 1) (σ ⊕ Fin r)) (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : HermiteCondition p m w (shift p m x Q)) (hslImpl : HermiteConditionCondition p m K x fun l k => (x l).coeff 0 * A l k)
    (hspanImpl : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : zMemRange p m w (shift p m x Q) ≠ 0) :
    natDegreeNeEval p m (elimCoeff_2 x ν) (zMemRange p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose bbImpl hAddEqMatrixIdentity hbbImpl using fun l' : σ ⊕ Fin r => hspanImpl fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let subgroupEquiv_3 : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => hAddEqMatrixIdentity l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * hAddEqMatrixIdentity l' a - ∑ k', A (.inr k) k' * bbImpl l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => bbImpl l' k
  have binaryPolynomialLam : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, elimCoeff_2 x ν l a * subgroupEquiv_3 a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := hbbImpl l' s
      have hx0 := hx (.inl s)
      simp only [elimCoeff_2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, subgroupEquiv_3, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * hAddEqMatrixIdentity l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * bbImpl l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * bbImpl l' k + ∑ a, (ν (.inl s, a)).coeff 0 * hAddEqMatrixIdentity l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [elimCoeff_2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, subgroupEquiv_3, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    hslImpl Ω (fun l l' => ∑ a, elimCoeff_2 x ν l a * subgroupEquiv_3 a l') b
  have hfunImpl : (fun l a => ∑ a', elimCoeff_2 x ν l a' * subgroupEquiv_3 a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (binaryPolynomialLam l a).symm
  rw [hfunImpl, Algebra.algebraMap_self, MvPolynomial.map_id, linearMapInProof, ← sumIdentity_25, hT, map_zero] at key
  exact key
end Section

end Arithmetic.V.GrowthSteps.PrimeCharPCondition_7
