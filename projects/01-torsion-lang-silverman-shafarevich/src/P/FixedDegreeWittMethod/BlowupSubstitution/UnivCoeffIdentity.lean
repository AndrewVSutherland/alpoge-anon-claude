module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Shift
public import P.FixedDegreeWittMethod.BlowupSubstitution.MvPolynomial3

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittVectorMethod.Core (rowInProof)
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)
open Arithmetic.V.GrowthSteps.PrimeCharPCondition_12

private lemma coeffIdentity_81 (hL : PrimeCharPCondition_4) (hI : PrimeShiftCondition) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K ι μ : Type} [Field K] [CharP K p] [Fintype ι] [Fintype μ] (Q : MatrixCoeffCarrier K (m + 1) ι) (D : ℕ)
    (e : ι → ℤ) (ε N : ℕ) (R : idealMvPowerSeries K fun _ : Option ι ⊕ ι => m + 1)
    (hR : ∀ (A : Type) [CommRing A] [Algebra K A] (x u' : Pt p ι A) (u : WittVector p A) (t : ι →
        A),
      (∀ l, IsUnit ((x l).coeff 0)) → IsUnit (u.coeff 0) → (∀ l, t l * (u' l).coeff 0 = u.coeff 0 ^
          ε) →
      (∀ l, rowInProof (m + 1) (x l * u ^ (-e l).toNat) (u ^ (e l).toNat * u' l)) →
      u.coeff 0 ^ (N * p ^ m) * ev K _ x Q = (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        ev K _ (Sum.elim (fun o : Option ι => o.elim u u') fun l => WittVector.teichmuller p (t l))
            R)
    (Ω : Type) [Field Ω] [Algebra K Ω] (x u' t : Pt p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (I : ProjectiveVarietiesCondition fun _ : μ => m + 1)
    (hx : ∀ l, (x l).coeff 0 ≠ 0) (hu : u.coeff 0 ≠ 0) (ht : ∀ l, t l * u' l = u ^ ε)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) (hy : ε ≠ 0 → ∀ a, y none a = 0)
    (hA : HermiteCondition p m (finsuppWeight_2 p m I) (shift p m x Q)) :
    u.coeff 0 ^ (N * p ^ m) * (natDegreeNeEval p m (fun l a => (x l).coeff 0 *
        (y (some l) a + e l * y none a / u.coeff 0)) (zMemRange p m (finsuppWeight_2 p m I) (shift p m x
            Q))).coeff I =
      (∏ l, (x l).coeff 0) ^ (D * p ^ m) *
        (ev K _ (elimWittVector p m (finsuppWeight_2 p m I) u u' (fun l => (t l).coeff 0) y) R).coeff I := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set w := finsuppWeight_2 p m I with hw
  obtain ⟨x', hlinImpl, hx0, hrel⟩ := coeffIdentity_38 (m := m) hL e x u' u y w hu hxu
  obtain ⟨hAb, nonnegativeLeMax⟩ := hI p m K Ω ι μ Q x _ x' w hA hlinImpl
  set mk := Ideal.Quotient.mk (idealInProof_9 p m μ Ω w) with hmkImpl
  set U := wittVector_9 m u (y none) with hU
  set U' : Pt p ι (idealMvPowerSeries Ω fun _ : μ => m + 1) := fun l => wittVector_9 m (u' l) fun a => (u' l).coeff 0 * y
      (some l) a
    with hU'
  set T : ι → idealMvPowerSeries Ω fun _ : μ => m + 1 := fun l => mvPolynomialInProof_174 m w ((t l).coeff 0) (y (some l)) with hT
  have hU0Impl : U.coeff 0 = C (u.coeff 0) + elimInrSuccPos m (y none) := wittVectorEqCoeff_5 m u _
  have hcU : constantCoeff (U.coeff 0) = u.coeff 0 := by
    rw [hU0Impl, map_add, constantCoeffEqZero_2, constantCoeff_C, add_zero]
  have hIdealEqRingHom : (Ideal.Quotient.mkₐ K (idealInProof_9 p m μ Ω w)).toRingHom = mk := RingHom.ext fun _ =>
      rfl
  have key := hR ((idealMvPowerSeries Ω fun _ : μ => m + 1) ⧸ idealInProof_9 p m μ Ω w) (Pt.map mk x') (Pt.map mk U')
    (WittVector.map mk U) (fun l => mk (T l))
    (fun l => by
      rw [Pt.map, WittVector.map_coeff]
      exact isUnitIdeal (by rw [hx0]; exact hx l))
    (by
      rw [WittVector.map_coeff]
      exact isUnitIdeal (by rw [hcU]; exact hu))
    (fun l => by
      have h0 : (t l).coeff 0 * (u' l).coeff 0 = u.coeff 0 ^ ε := by
        have := congrArg (fun z => WittVector.constantCoeff z) (ht l)
        simp only [map_mul, map_pow, WittVector.constantCoeff_apply] at this
        exact this
      have hCoeffIdentity_13 : (U' l).coeff 0 = C ((u' l).coeff 0) * (1 + elimInrSuccPos m (y (some l))) := by
        rw [hU', wittVectorEqCoeff_5, mulIdentity_163]; ring
      rw [Pt.map, WittVector.map_coeff, WittVector.map_coeff, ← map_mul, ← map_pow, hCoeffIdentity_13, hT]
      simp only [mvPolynomialInProof_174]
      have hg : C ((t l).coeff 0) * (∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m (y (some l))) ^ i) *
          (C ((u' l).coeff 0) * (1 + elimInrSuccPos m (y (some l)))) =
          C (u.coeff 0 ^ ε) - C (u.coeff 0 ^ ε) * (-elimInrSuccPos m (y (some l))) ^ (w + 1) := by
        rw [← h0, map_mul]
        have := mul_neg_geom_sum (-elimInrSuccPos m (y (some l))) (w + 1)
        rw [sub_neg_eq_add] at this
        linear_combination (C ((t l).coeff 0) * C ((u' l).coeff 0)) * this
      rw [hg, map_sub, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr
        (powMemIdeal_2 (by rw [map_neg, constantCoeffEqZero_2, neg_zero]) w), mul_zero,
            sub_zero]
      rcases eq_or_ne ε 0 with h | h
      · simp [h]
      · rw [hU0Impl, show y none = fun _ => 0 from funext (hy h)]
        simp [elimInrSuccPos, map_pow])
    (fun l => by
      have := hrel l
      simpa only [map_mul, map_pow, Pt.map] using this)
  have hL' : mk (U.coeff 0 ^ (N * p ^ m) * ev K _ x' Q) =
      mk ((∏ l, (x' l).coeff 0) ^ (D * p ^ m) * ev K _ (elimWittVector p m w u u' (fun l => (t l).coeff
          0) y) R) := by
    have e1 : ev K _ (Pt.map mk x') Q = mk (ev K _ x' Q) := by
      rw [← hIdealEqRingHom, ← aevalIdentity_11]; rfl
    have e2 : ev K _ (Sum.elim (fun o : Option ι => o.elim (WittVector.map mk U) (Pt.map mk U'))
        fun l => WittVector.teichmuller p (mk (T l))) R =
        mk (ev K _ (elimWittVector p m w u u' (fun l => (t l).coeff 0) y) R) := by
      refine Eq.trans (congrArg (fun z => ev K (fun _ : Option ι ⊕ ι => m + 1) z R) (funext fun z
          => ?_))
        (aevalIdentity_11 (Ideal.Quotient.mkₐ K (idealInProof_9 p m μ Ω w)) _ R).symm
      rw [hIdealEqRingHom]
      rcases z with (_ | l) | l
      · rfl
      · rfl
      · change WittVector.teichmuller p _ = WittVector.map _ (WittVector.teichmuller p _)
        rw [WittVector.map_teichmuller]
    rw [e1, e2] at key
    simpa only [map_mul, map_pow, map_prod, Pt.map, WittVector.map_coeff] using key
  have hb : constantCoeff ((∏ l, (x' l).coeff 0) ^ (D * p ^ m)) ≠ 0 := by
    rw [map_pow, map_prod]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => by rw [hx0]; exact hx l)
  have hc := constantCoeffIdentity_4 hAb hL' hb rfl
  rw [map_pow, hcU, map_pow, map_prod] at hc
  simp only [hx0] at hc
  rw [← hc, ← nonnegativeLeMax]
  simp only [zMemRange, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

private def finsuppWeight_3 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : ProjectiveVarietiesCondition dep) : ℕ :=
  Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) a

private def depInProof_53 (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) : Set (idealMvPowerSeries K dep)
    :=
  {x | ∀ a ∈ x.support, (finsuppWeight_3 p a : ℤ) ≤ γ}

private lemma mulMemDep_11 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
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

private lemma depBound_6 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : idealMvPowerSeries K dep} (hx : x ∈ depInProof_53 p dep K γ) (h : γ ≤ δ) : x ∈ depInProof_53 p dep K δ :=
  fun a ha => (hx a ha).trans h

private lemma depMembership_20 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : elimInr dep) :
    X v ∈ depInProof_53 p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum_single_index]

private def depInProof_4 (p m : ℕ) (ζ μ K : Type) [Field K] :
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

private lemma monotoneDep (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (depInProof_4 p m ζ μ K).F :=
  fun _ _ h _ hP b => depBound_6 (hP b) (by linarith)

private lemma addMemDep_2 {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ} {c : idealMvPowerSeries K fun _ : ζ => m + 1}
    (hc : c ∈ depInProof_53 p _ K γ) : (C c : idealMvPowerSeries _ fun _ : μ => m + 1) ∈ (depInProof_4 p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [finsuppWeight_3] using hc a ha
  · simp at ha

private lemma addMemDep {p m : ℕ} {ζ μ K : Type} [Field K] (v : elimInr fun _ : μ => m + 1) :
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

private lemma sumMembership_30 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {γ : ℤ} {m : ℕ}
    {α : Type} (s : Finset α) (f : α → WittVector p S) (h : ∀ i ∈ s, WittVectorDegrees.AnalyticAtCondition Φ γ m (f i)) :
    WittVectorDegrees.AnalyticAtCondition Φ γ m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _; simp [(Φ.F _).zero_mem]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun i hi' => h i (Finset.mem_insert_of_mem
        hi'))

private lemma univGt {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p m ζ μ K) (-1) m (aevalIdentity p (fun _ : μ => m + 1) (idealMvPowerSeries K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [aevalIdentity, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := addMemDep (p := p) (ζ := ζ) (K := K) (⟨(k, j), Nat.lt_succ_of_le hj⟩ : elimInr fun _ : μ
      => m + 1)
  simpa using this

private lemma depWittVector_3 {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    (a : WittVector p (idealMvPowerSeries K fun _ : ζ => m + 1)) (c : μ → idealMvPowerSeries K fun _ : ζ => m + 1)
    (ha : ∀ j ≤ m, a.coeff j ∈ depInProof_53 p _ K (p ^ j : ℕ)) (hc : ∀ k, c k ∈ depInProof_53 p _ K 2) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p m ζ μ K) 1 m (wittVector_9 m a c) := by
  unfold wittVector_9
  refine WittVectorDegrees.AnalyticAtCondition.add ?_ (sumMembership_30 _ _ fun k _ => ?_)
  · intro j hj
    rw [WittVector.map_coeff]
    have := addMemDep_2 (μ := μ) (ha j hj)
    simpa using this
  · have h := (WittVectorDegrees.AnalyticAtCondition.lamWittVector (m := m) (p := p) (addMemDep_2 (μ := μ) (hc k))).mul (univGt (p :=
      p) (ζ := ζ) (K := K) k)
    norm_num at h
    exact h

private lemma powMembership_4 {S : Type} [CommRing S] (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

private lemma depMembership_26 {p m w : ℕ} {ζ μ K : Type} [Field K] [Fintype μ]
    {t : idealMvPowerSeries K fun _ : ζ => m + 1} {c : μ → idealMvPowerSeries K fun _ : ζ => m + 1} (ht : t ∈ depInProof_53 p _ K 1)
    (hc : ∀ k, c k ∈ depInProof_53 p _ K 1) : mvPolynomialInProof_174 m w t c ∈ (depInProof_4 p m ζ μ K).F 1 := by
  unfold mvPolynomialInProof_174
  have hL : elimInrSuccPos m c ∈ (depInProof_4 p m ζ μ K).F 0 := by
    unfold elimInrSuccPos
    refine AddSubgroup.sum_mem _ fun k _ => ?_
    have := (depInProof_4 p m ζ μ K).mul (addMemDep_2 (μ := μ) (hc k))
      (addMemDep (p := p) (ζ := ζ) (K := K) (⟨(k, 0), Nat.succ_pos m⟩ : elimInr fun _ : μ => m + 1))
    simpa using this
  have hs : ∑ i ∈ Finset.range (w + 1), (-elimInrSuccPos m c) ^ i ∈ (depInProof_4 p m ζ μ K).F 0 :=
    AddSubgroup.sum_mem _ fun i _ => powMembership_4 _ (AddSubgroup.neg_mem _ hL) i
  simpa using (depInProof_4 p m ζ μ K).mul (addMemDep_2 (μ := μ) ht) hs

private lemma aevalIdentityMemDep {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (aevalIdentity p (fun _ : ζ => m + 1) K v).coeff j ∈ depInProof_53 p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := depMembership_20 (p := p) (K := K) (dep := fun _ : ζ => m + 1) ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [aevalIdentity, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

private lemma aevalIdentityMemPow {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) :
    (aevalIdentity p (fun _ : ζ => m + 1) K v).coeff 0 ∈ depInProof_53 p (fun _ : ζ => m + 1) K 1 := by
  simpa using aevalIdentityMemDep (p := p) (K := K) v 0 (Nat.zero_le m)

private lemma powEqFinsupp {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : ProjectiveVarietiesCondition fun _ : ζ => m + 1) :
    asIdealEqP p 1 a * (p : ℝ) ^ m = finsuppWeight_3 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natDegreeBound, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma finsuppEqFinsuppWeight {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v : elimInr dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (finsuppWeight_3 p a : ℤ) := by
  simp only [finsuppWeight_3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

private lemma univInProof_13 {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι μ : Type} [Field K]
    [Fintype μ] (k θ : ℕ) (R : idealMvPowerSeries K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ submoduleDep p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (I : ProjectiveVarietiesCondition fun _ : μ => m + 1)
    (hI : asIdealEqP p 1 I ≤ θ) :
    let univ := aevalIdentity p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K
    (ev K _ (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none))) (fun l => univ (.inl (.inl
        (some l))))
      (fun l => (univ (.inl (.inr l))).coeff 0) (fun o a => (univ (.inr (o, a))).coeff 0)) R).coeff
          I ∈
      submoduleDep p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 1 (k + θ : ℕ) := by
  intro univ
  have hΦ := monotoneDep p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K
  set Φ := depInProof_4 p m ((Option ι ⊕ ι) ⊕ Option ι × μ) μ K with depInProof_147
  have hargs : ∀ z, WittVectorDegrees.AnalyticAtCondition Φ 1 m (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · exact depWittVector_3 _ _ (fun j hj => aevalIdentityMemDep _ j hj)
        (fun k => depBound_6 (aevalIdentityMemPow _) (by norm_num))
    · have hc : ∀ b, (univ (.inl (.inl (some l)))).coeff 0 * (univ (.inr (some l, b))).coeff 0 ∈
          depInProof_53 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K 2 := fun b => by
        have h := mulMemDep_11
          (aevalIdentityMemPow (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inl (.inl (some l))))
          (aevalIdentityMemPow (p := p) (K := K) (m := m) (ζ := (Option ι ⊕ ι) ⊕ Option ι × μ)
            (.inr (some l, b)))
        norm_num at h
        exact h
      exact depWittVector_3 _ _ (fun j hj => aevalIdentityMemDep _ j hj) hc
    · exact WittVectorDegrees.AnalyticAtCondition.lamWittVector (depMembership_26 (aevalIdentityMemPow _) fun k => aevalIdentityMemPow _)
  have hG : ev K _ (elimWittVector p m (finsuppWeight_2 p m I) (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)
      (fun o a => (univ (.inr (o, a))).coeff 0)) R ∈ Φ.F ((k * p ^ m : ℕ) : ℤ) := by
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
  rw [submoduleDep, mem_restrictSupport_iff]
  intro a ha
  have h1 := hG I a ha
  have h2 := powEqFinsupp (p := p) a
  have h3 := powEqFinsupp (p := p) I
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change asIdealEqP p 1 a ≤ ((k + θ : ℕ) : ℝ)
  have h1Impl : (finsuppWeight_3 p a : ℝ) ≤ k * (p : ℝ) ^ m + finsuppWeight_3 p I := by exact_mod_cast h1
  have h4 : asIdealEqP p 1 I * (p : ℝ) ^ m ≤ θ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right hI hpmImpl.le
  have : asIdealEqP p 1 a * (p : ℝ) ^ m ≤ ((k + θ : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this hpmImpl

theorem univCoeffIdentity : ArithmeticCondition_61 := by
  intro hL hI p _ m K ι μ _ _ _ _ Q D k θ e ε N I hT hθ
  obtain ⟨R, aevalCoeff_5, hR⟩ := hT
  refine ⟨_, univInProof_13 k θ R aevalCoeff_5 I hθ, ?_⟩
  intro Ω _ _ x u' t u y w hx hu ht hxu hy hA hw
  have hww : w = finsuppWeight_2 p m I := hw.symm
  subst hww
  rw [coeffIdentity_81 hL hI Q D e ε N R hR Ω x u' t u (fun o a => (y (o, a)).coeff 0) I hx hu ht hxu
    (fun h a => by simp [hy h a]) hA]
  congr 1
  set φ := ev K (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1)
    (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) with hφ
  have hφc : ∀ P : idealMvPowerSeries (idealMvPowerSeries K fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) fun _ : μ => m + 1,
      φ (P.coeff I) = (MvPolynomial.mapAlgHom φ P).coeff I := fun P => by
    rw [MvPolynomial.mapAlgHom_apply, coeff_map]; rfl
  have hmapImpl : (MvPolynomial.mapAlgHom (σ := elimInr fun _ : μ => m + 1) φ).toRingHom =
      MvPolynomial.map (φ : _ →+* Ω) := RingHom.ext fun P => by simp
  rw [hφc, aevalIdentity_11 (MvPolynomial.mapAlgHom φ), hmapImpl, mvPolynomialEqWittVector]
  have hX : ∀ v : (Option ι ⊕ ι) ⊕ Option ι × μ, ∀ j (hj : j < m + 1),
      φ (X (σ := elimInr fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) ⟨(v, j), hj⟩) =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff j := by
    intro v j hj
    rw [hφ]
    unfold ev
    erw [aeval_X]
  have hE : ∀ v, rowInProof (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v)
      (WittVector.map (φ : _ →+* Ω) (aevalIdentity p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v))
          := by
    intro v j hj
    rw [WittVector.map_coeff]
    simp only [aevalIdentity, WittVector.coeff_mk, dite_eq_left hj]
    exact (hX v j hj).symm
  have h0 : ∀ v, (WittVector.map (φ : _ →+* Ω)
      (aevalIdentity p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K v)).coeff 0 =
        (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y v).coeff 0 :=
    fun v => ((hE v) 0 (Nat.succ_pos m)).symm
  have hc := evalIdentityWittVectorEq (K := K) m (finsuppWeight_2 p m I) (hE (.inl (.inl none)))
    (fun l => hE (.inl (.inl (some l)))) (fun l => (h0 (.inl (.inl (some l)))).symm)
    (fun l => (t l).coeff 0) (fun o a => (y (o, a)).coeff 0) R
  refine Eq.trans (congrArg (fun P => P.coeff I) hc) ?_
  have ht0Impl : (fun l => (t l).coeff 0) = (φ : _ →+* Ω) ∘ fun l =>
      (aevalIdentity p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inl (.inr l))).coeff 0 :=
    funext fun l => (h0 (.inl (.inr l))).symm.trans (by rw [WittVector.map_coeff]; rfl)
  have hy0 : (fun o a => (y (o, a)).coeff 0) = fun o a => (φ : _ →+* Ω)
      ((aevalIdentity p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × μ => m + 1) K (.inr (o, a))).coeff 0) :=
    funext fun o => funext fun a => (h0 (.inr (o, a))).symm.trans (by rw [WittVector.map_coeff])
  rw [ht0Impl, hy0]

end Arithmetic.V.GrowthSteps
