import P.FixedDegreeWittMethod.WittCoordinateIdeals.ArithmeticFixedDegreeCondition2
import P.FixedDegreeWittMethod.BlowupSubstitution.MvPolynomial3

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.PrimeCharPCondition_12
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.WittVectorMethod.Core (rowInProof)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace ConstantCoeffApplyTeichmullerTheory

def finsuppWeight_3 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : ProjectiveVarietiesCondition dep) : ℕ :=
  Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) a

def depInProof_53 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) :
    Set (idealMvPowerSeries K dep) :=
  {x | ∀ a ∈ x.support, (finsuppWeight_3 p a : ℤ) ≤ γ}

lemma mulMemDep_11 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : idealMvPowerSeries K dep} (hx : x ∈ depInProof_53 p dep K γ) (hy : y ∈ depInProof_53 p dep K δ) :
    x * y ∈ depInProof_53 p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold finsuppWeight_3 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

lemma depBound_6 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : idealMvPowerSeries K dep} (hx : x ∈ depInProof_53 p dep K γ) (h : γ ≤ δ) : x ∈ depInProof_53 p dep K δ :=
  fun a ha => (hx a ha).trans h

lemma depMembership_20 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : elimInr dep) :
    X v ∈ depInProof_53 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]

def depInProof_4 (p m : ℕ) (ζ μ K : Type) [Field K] :
    WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (idealMvPowerSeries K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ depInProof_53 p (fun _ : ζ => m + 1) K (γ + finsuppWeight_3 p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [finsuppWeight_3]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := mulMemDep_11 (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : finsuppWeight_3 p b = finsuppWeight_3 p b₁ + finsuppWeight_3 p b₂ := by rw [← hb]; unfold finsuppWeight_3; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

lemma monotoneDep (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (depInProof_4 p m ζ μ K).F :=
  fun _ _ h _ hP b => depBound_6 (hP b) (by linarith)

lemma addMemDep_2 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ}
    {c : idealMvPowerSeries K fun _ : ζ => m + 1} (hc : c ∈ depInProof_53 p _ K γ) :
    (C c : idealMvPowerSeries _ fun _ : μ => m + 1) ∈ (depInProof_4 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [finsuppWeight_3] using hc a ha
  · simp at ha

lemma addMemDep {p m : ℕ} {ζ μ K : Type} [Field K] (v : elimInr fun _ : μ => m + 1) :
    (X v : idealMvPowerSeries (idealMvPowerSeries K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (depInProof_4 p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

lemma univGt {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p m ζ μ K) (-1) m (aevalIdentity p (fun _ : μ => m + 1) (idealMvPowerSeries K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [aevalIdentity, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := addMemDep (p := p) (ζ := ζ) (K := K)
    (⟨(k, j), Nat.lt_succ_of_le hj⟩ : elimInr fun _ : μ => m + 1)
  simpa using this

lemma powMembership_4 {S : Type} [CommRing S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

lemma prodMembership_5 {S α : Type} [CommRing S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (s : Finset α) (f : α → S)
    (h : ∀ i ∈ s, f i ∈ Φ.F 0) : ∏ i ∈ s, f i ∈ Φ.F 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using Φ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma aevalIdentityMemDep {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (aevalIdentity p (fun _ : ζ => m + 1) K v).coeff j ∈ depInProof_53 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := depMembership_20 (p := p) (K := K) (dep := fun _ : ζ => m + 1)
    ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [aevalIdentity, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

lemma powEqFinsupp {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : ProjectiveVarietiesCondition fun _ : ζ => m + 1) :
    asIdealEqP p 1 a * (p : ℝ) ^ m = finsuppWeight_3 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natDegreeBound, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

lemma finsuppEqFinsuppWeight {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v : elimInr dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (finsuppWeight_3 p a : ℤ) := by
  simp only [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

def elimInr_27 (m : ℕ) {μ : Type} (o : μ) : elimInr fun _ : μ => m + 1 := ⟨(o, 0), Nat.succ_pos m⟩

def elimInr_33 (m : ℕ) {μ S : Type} [CommRing S] (o : μ) : idealMvPowerSeries S fun _ : μ => m + 1 :=
  X (elimInr_27 m o)

lemma aevalIdentityEqBottom {p m : ℕ} {μ S : Type} [CommRing S] (o : μ) :
    (aevalIdentity p (fun _ : μ => m + 1) S o).coeff 0 = elimInr_33 m o := by
  simp [aevalIdentity, WittVector.coeff_mk, elimInr_33, elimInr_27]

def rangeElimInr (m b : ℕ) {μ S : Type} [CommRing S] (t : S) (o : μ) :
    idealMvPowerSeries S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (b + 1), (-elimInr_33 m o) ^ i

def elimWittVector_3 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S : Type} [CommRing S]
    (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    Pt p (Option ι ⊕ ι) (idealMvPowerSeries S fun _ : Option ι => m + 1) :=
  Sum.elim (fun o => o.elim
      (WittVector.map C u + (δ : WittVector p _) * aevalIdentity p (fun _ : Option ι => m + 1) S none)
      fun l => WittVector.map C (u' l) * (1 + aevalIdentity p (fun _ : Option ι => m + 1) S (some l)))
    fun l => WittVector.teichmuller p (rangeElimInr m b (t l) (some l))

lemma wittVectorIdentity_84 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) : ((δ : ℕ) : WittVector p A) = WittVector.teichmuller p (δ : A) := by
  rcases hδ with rfl | rfl
  · simp
  · simp

lemma mvPolynomialEqWittVector_2 (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S S' : Type} [CommRing S]
    [CommRing S'] (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    Pt.map (MvPolynomial.map f) (elimWittVector_3 p m b δ u u' t) =
      elimWittVector_3 p m b δ (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t) := by
  have hC : ∀ a : WittVector p S, WittVector.map (MvPolynomial.map f)
      (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Option ι => m + 1) a) =
        WittVector.map C (WittVector.map f a) := fun a => by
    ext j; simp [WittVector.map_coeff]
  funext z
  rcases z with (_ | l) | l
  · simp only [Pt.map, elimWittVector_3, Sum.elim_inl, Option.elim, map_add, map_mul, map_natCast, hC,
      wittVectorEqAevalIdentity_2]
  · simp only [Pt.map, elimWittVector_3, Sum.elim_inl, Option.elim, map_add, map_mul, map_one, hC,
      wittVectorEqAevalIdentity_2]
  · simp only [Pt.map, elimWittVector_3, Sum.elim_inr, WittVector.map_teichmuller, rangeElimInr,
      elimInr_33, map_mul, map_C, map_sum, map_pow, map_neg, Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [MvPolynomial.map_X]

lemma wittVectorTruncateEq {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (m b δ : ℕ)
    {ι S : Type} [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : rowInProof (m + 1) u v) (hu' : ∀ l, rowInProof (m + 1) (u' l) (v' l)) (t : ι → S)
    (R : idealMvPowerSeries K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (elimWittVector_3 p m b δ u u' t) R = ev K _ (elimWittVector_3 p m b δ v v' t) R := by
  have hC : ∀ {a a' : WittVector p S}, rowInProof (m + 1) a a' →
      WittVector.truncate (m + 1) (WittVector.map (C : S →+* idealMvPowerSeries S fun _ : Option ι => m + 1) a) =
        WittVector.truncate (m + 1) (WittVector.map C a') := fun {a a'} h => by
    rw [← wittVectorIff]
    intro j hj
    simp [WittVector.map_coeff, h j hj]
  apply PrimeCharPCondition_12.evalIdentity_5
  rintro ((_ | l) | l)
  · rw [wittVectorIff]
    simp only [elimWittVector_3, Sum.elim_inl, Option.elim, map_add, map_mul, hC hu]
  · rw [wittVectorIff]
    simp only [elimWittVector_3, Sum.elim_inl, Option.elim, map_add, map_mul, hC (hu' l)]
  · exact fun _ _ => rfl

lemma depMembership_33 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (c : K) {γ : ℤ}
    (hγ : 0 ≤ γ) : (C c : idealMvPowerSeries K dep) ∈ depInProof_53 p dep K γ := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h; simpa [finsuppWeight_3] using hγ
  · exact absurd rfl ha

lemma depWittVector_5 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K]
    (a : WittVector p (idealMvPowerSeries K fun _ : ζ => m + 1)) (γ : ℕ)
    (ha : ∀ j ≤ m, a.coeff j ∈ depInProof_53 p (fun _ : ζ => m + 1) K (γ * p ^ j : ℕ)) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p m ζ μ K) γ m (WittVector.map C a) := by
  intro j hj
  rw [WittVector.map_coeff]
  have := addMemDep_2 (μ := μ) (ha j hj)
  simpa using this

lemma elimInrMemDep {p m : ℕ} {ζ μ K : Type} [Field K] (o : μ) :
    (elimInr_33 m o : idealMvPowerSeries (idealMvPowerSeries K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈ (depInProof_4 p m ζ μ K).F 0 :=
  monotoneDep p m ζ μ K (by norm_num) (addMemDep (p := p) (ζ := ζ) (K := K)
    (⟨(o, 0), Nat.succ_pos m⟩ : elimInr fun _ : μ => m + 1))

def elimInr_24 (p : ℕ) [Fact p.Prime] (m b δ D : ℕ) {K ι S : Type} [Field K] [CommRing S]
    [Algebra K S] [Fintype ι] (R : idealMvPowerSeries K fun _ : Option ι ⊕ ι => m + 1) (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) : idealMvPowerSeries S fun _ : Option ι => m + 1 :=
  (∏ l, (1 + elimInr_33 m (some l)) ^ (D * p ^ m)) * ev K _ (elimWittVector_3 p m b δ u u' t) R

def aevalIdentity_149 (p : ℕ) (m : ℕ) (K ι κ : Type) [CommRing K] :
    Pt p ((Option ι ⊕ ι) ⊕ Option ι × κ) (idealMvPowerSeries K fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) :=
  aevalIdentity p _ K

lemma elimInrMemAdd {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι κ : Type} [Field K]
    [Fintype ι] (b δ D k θ : ℕ) (hδ : δ = 0 ∨ δ = 1)
    (R : idealMvPowerSeries K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ submoduleDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (J : ProjectiveVarietiesCondition fun _ : Option ι => m + 1)
    (hJImpl : finsuppWeight_3 p J < (θ + 1) * p ^ m) :
    (elimInr_24 p m b δ D R (aevalIdentity_149 p m K ι κ (.inl (.inl none)))
      (fun l => aevalIdentity_149 p m K ι κ (.inl (.inl (some l))))
      (fun l => (aevalIdentity_149 p m K ι κ (.inl (.inr l))).coeff 0)).coeff J ∈
      submoduleDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) K 1 (k + θ + 1 : ℕ) := by
  set ζ := (Option ι ⊕ ι) ⊕ Option ι × κ
  set univ := aevalIdentity_149 p m K ι κ with huniv
  have hΦ := monotoneDep p m ζ (Option ι) K
  set Φ := depInProof_4 p m ζ (Option ι) K with depInProof_147
  have hu1 : ∀ v : ζ, WittVectorDegrees.AnalyticAtCondition Φ 1 m (WittVector.map C (univ v)) := fun v =>
    depWittVector_5 _ 1 fun j hj => by
      have := aevalIdentityMemDep (p := p) (K := K) v j hj
      simp only [one_mul]
      exact this
  have hu2 : ∀ v : ζ, WittVectorDegrees.AnalyticAtCondition Φ 2 m (WittVector.map C (univ v)) := fun v =>
    depWittVector_5 _ 2 fun j hj => depBound_6 (p := p) (x := (univ v).coeff j)
      (aevalIdentityMemDep (p := p) (K := K) v j hj) (by
      push_cast
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      linarith)
  have hargs : ∀ z, WittVectorDegrees.AnalyticAtCondition Φ 1 m (elimWittVector_3 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · simp only [elimWittVector_3, Sum.elim_inl, Option.elim]
      refine (hu1 _).add ?_
      rw [wittVectorIdentity_84 hδ, ← map_natCast (C : idealMvPowerSeries K (fun _ : ζ => m + 1) →+* _)]
      have hc : ((δ : idealMvPowerSeries K fun _ : ζ => m + 1)) ∈ depInProof_53 p (fun _ : ζ => m + 1) K 2 := by
        rw [← map_natCast (C : K →+* idealMvPowerSeries K fun _ : ζ => m + 1)]
        exact depMembership_33 _ (by norm_num)
      have h := (WittVectorDegrees.AnalyticAtCondition.lamWittVector (m := m) (p := p) (addMemDep_2 (μ := Option ι) hc)).mul
        (univGt (p := p) (ζ := ζ) (K := K) (none : Option ι))
      norm_num at h
      exact h
    · simp only [elimWittVector_3, Sum.elim_inl, Option.elim, mul_add, mul_one]
      have h := (hu2 (.inl (.inl (some l)))).mul
        (univGt (p := p) (ζ := ζ) (K := K) (some l : Option ι))
      norm_num at h
      exact (hu1 _).add h
    · simp only [elimWittVector_3, Sum.elim_inr]
      refine WittVectorDegrees.AnalyticAtCondition.lamWittVector ?_
      have ht0Impl : (univ (.inl (.inr l))).coeff 0 ∈ depInProof_53 p (fun _ : ζ => m + 1) K 1 := by
        have := aevalIdentityMemDep (p := p) (K := K) (m := m) (Sum.inl (Sum.inr l) : ζ) 0
          (Nat.zero_le m)
        simp only [pow_zero, Nat.cast_one] at this
        exact this
      have ht : C ((univ (.inl (.inr l))).coeff 0) ∈ Φ.F 1 := addMemDep_2 ht0Impl
      have hs : ∑ i ∈ Finset.range (b + 1), (-elimInr_33 m (some l)) ^ i ∈ Φ.F 0 :=
        AddSubgroup.sum_mem _ fun i _ => powMembership_4 _ (AddSubgroup.neg_mem _ (elimInrMemDep _)) i
      simpa [rangeElimInr] using Φ.mul ht hs
  have hG : ev K _ (elimWittVector_3 p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)) R ∈
        Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine addMemDep_2 (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [finsuppWeight_3]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [finsuppEqFinsuppWeight]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := powEqFinsupp (p := p) a
      have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 hpmImpl.le
      exact_mod_cast this
  have hP0 : ∏ l, (1 + elimInr_33 m (some l)) ^ (D * p ^ m) ∈ Φ.F 0 :=
    prodMembership_5 _ _ _ fun l _ => powMembership_4 _ ((Φ.F 0).add_mem (by simpa using Φ.one)
      (elimInrMemDep _)) _
  have hP := Φ.mul hP0 hG
  rw [zero_add] at hP
  rw [submoduleDep, mem_restrictSupport_iff]
  intro a ha
  have h1 := hP J a ha
  have h2 := powEqFinsupp (p := p) a
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change asIdealEqP p 1 a ≤ ((k + θ + 1 : ℕ) : ℝ)
  have h1Impl : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m + finsuppWeight_3 p J := by exact_mod_cast h1
  have hJ' : (finsuppWeight_3 p J : ℝ) ≤ (θ + 1) * (p : ℝ) ^ m := by exact_mod_cast hJImpl.le
  have : asIdealEqP p 1 a * (p : ℝ) ^ m ≤ ((k + θ + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this hpmImpl



lemma finsuppWeightLeIndex {p : ℕ} {m Γ : ℕ} {μ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (J : ProjectiveVarietiesCondition fun _ : μ => m + 1) : finsuppWeight_3 p J ≤ index p m Γ J := by
  unfold finsuppWeight_3 index
  simp only [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul]
  have hvImpl := v.2
  refine Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ?_)
  simp at hvImpl; omega

lemma indexIdentity_2 {p : ℕ} {m Γ : ℕ} {ι : Type} (J : ProjectiveVarietiesCondition fun _ : Option ι => m + 1)
    (n : ℕ) : index p m Γ (J + Finsupp.single (elimInr_27 m none) n) = index p m Γ J + n * Γ := by
  unfold index
  rw [map_add]
  erw [Finsupp.weight_single]
  simp [elimInr_27, mul_comm]

lemma powMemMul_6 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (n : ℕ) (w : η → WittVector p S) {a : S} {d : ℝ}
    (ha : a ∈ submoduleInProof_17 p K n w d) (e : ℕ) : a ^ e ∈ submoduleInProof_17 p K n w (e * d) := by
  obtain ⟨_, h1, hmul, -⟩ := hSLImpl p K n η S w
  induction e with
  | zero => simpa using h1
  | succ e ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih ha
    convert this using 2
    push_cast; ring

lemma addMembership_4 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m : ℕ) (w : η → WittVector p S) (z : ℤ) :
    (z : S) ∈ submoduleInProof_17 p K (m + 1) w 0 := by
  obtain ⟨-, -, -, -, hint, -⟩ := hSLImpl p K (m + 1) η S w
  have := hint z 0 (Nat.succ_pos m)
  rw [← WittVector.constantCoeff_apply, map_intCast] at this
  simpa using this

lemma coeffMemAdd_5 (hSLImpl : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m c : ℕ) (w : η → WittVector p S)
    {a : WittVector p S} (ha : OfEquivEquivCondition p K (m + 1) w c a) :
    a.coeff 0 ^ p ^ m ∈ submoduleInProof_17 p K (m + 1) w c := by
  have h := powMemMul_6 hSLImpl (m + 1) w (ha 0 (Nat.succ_pos m)) (p ^ m)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h using 2
  push_cast
  field_simp
  ring

end ConstantCoeffApplyTeichmullerTheory

end Arithmetic.FixedDegree
