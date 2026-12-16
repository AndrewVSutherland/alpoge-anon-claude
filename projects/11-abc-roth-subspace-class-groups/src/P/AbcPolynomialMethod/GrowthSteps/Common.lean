import P.AbcPolynomialMethod.GrowthSteps.MvPolynomial
import P.AbcPolynomialMethod.GrowthSteps.SupportCoeff

noncomputable section

namespace ExplicitBounds.WittVectorMonotoneTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open SharpInequalityReduction (ExplicitBoundsCarrier_2 PrimeCharPCondition_47)

section weights
variable {p : ℕ} [Fact p.Prime]

private theorem finsuppIdentity_19 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, mul_left_comm]

theorem finsuppLePow {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjectiveVarietiesCondition fun _ : ι => n}
    {c : ℕ} (h : asIdealEqP p 1 a ≤ c) : Finsupp.weight (depInProof_2 p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  exact_mod_cast (finsuppIff hn a c).1 h

theorem cBound_3 {ι : Type} {n : ℕ} (hn : 0 < n) {a : ProjectiveVarietiesCondition fun _ : ι => n}
    {c : ℕ} (h : Finsupp.weight (depInProof_2 p) a ≤ c * (p : ℤ) ^ (n - 1)) : asIdealEqP p 1 a ≤ c :=
  (finsuppIff hn a c).2 (by exact_mod_cast h)

end weights

section affine
variable {p : ℕ} {K : Type} [Field K] {s n : ℕ}

variable (K s n) in
private abbrev ExplicitBoundsCarrier_12 : Type := idealMvPowerSeries (ExplicitBoundsCarrier_2 K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
private abbrev mvPolynomialDep_7 : WittVectorDegrees.MulCompatibleAddSubgroups (ExplicitBoundsCarrier_12 K s n) :=
  WittVectorDegrees.mvPolynomialInProof_14 _ fun v => -depInProof_2 p v

variable (p s n) in
private def elimInProof_67 (v : elimInr fun _ : Option (Fin s) => n) : ℤ :=
  if v.1.1 = none then 0 else depInProof_2 p v

variable (p K s n) in
private abbrev mvPolynomialDep_8 : WittVectorDegrees.MulCompatibleAddSubgroups (ExplicitBoundsCarrier_12 K s n) :=
  mvPolynomialInProof_29 (WittVectorDegrees.mvPolynomialInProof_14 K (depInProof_2 p)) (-Finsupp.weight (elimInProof_67 p s n))

variable (K s) in
def mvPolynomialPolynomial_5 : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K :=
  aeval fun o => o.elim 1 X

private theorem finsuppBound_21 {f : ExplicitBoundsCarrier_12 K s n} {x : ℤ}
    (hf : f ∈ (mvPolynomialDep_7 p K s n).F x) {a : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n}
    (ha : a ∈ f.support) : -x ≤ Finsupp.weight (depInProof_2 p) a := by
  have h := WittVectorDegrees.mvPolynomialIffSupport.1 hf a ha
  have := finsuppIdentity_19 (-1) (depInProof_2 p) a
  simp only [neg_one_mul] at this
  rw [this] at h
  linarith

private theorem algebraMapMembership_49 (c : K) :
    algebraMap K (ExplicitBoundsCarrier_12 K s n) c ∈ (mvPolynomialDep_7 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WittVectorDegrees.mvPolynomialMembership _ _

private theorem algebraMapMembership_37 (c : K) :
    algebraMap K (ExplicitBoundsCarrier_12 K s n) c ∈ (mvPolynomialDep_8 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact mvPolynomialMembership_4 _ (WittVectorDegrees.mvPolynomialMembership _ _)

private theorem finsuppNonneg_4 (a : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n) :
    0 ≤ Finsupp.weight (elimInProof_67 p s n) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_nonneg fun v _ => ?_
  unfold elimInProof_67 depInProof_2
  split_ifs <;> positivity

variable [Fact p.Prime]

variable (p K s n) in
def commonInProof : Pt p (Option (Fin s)) (ExplicitBoundsCarrier_2 K n (Fin s)) :=
    fun o => o.elim 1 (aevalIdentity p _ K)

omit [Fact p.Prime] in
private theorem fMembership_39 (f : ExplicitBoundsCarrier_12 K s n) :
    f ∈ (mvPolynomialDep_7 p K s n).F 0 := by
  refine WittVectorDegrees.mvPolynomialIffSupport.2 fun a _ => ?_
  have := finsuppIdentity_19 (-1) (depInProof_2 p) a
  simp only [neg_one_mul] at this
  rw [this]
  linarith [finsuppNonneg (p := p) a]

omit [Fact p.Prime] in
private theorem aevalIdentity_700 (o : Option (Fin s)) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_7 p K s n) (-1) m (aevalIdentity p _ (ExplicitBoundsCarrier_2 K n (Fin s)) o) :=
  univGt _ o m fun v _ => by
    rw [neg_one_mul]
    exact WittVectorDegrees.mvPolynomialMembership_2 _ v

omit [Fact p.Prime] in
private theorem aevalIdentity_680 (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_8 p K s n) 0 m (aevalIdentity p _ (ExplicitBoundsCarrier_2 K n (Fin s)) none) :=
  univGt _ none m fun v hvImpl => mvPolynomialMembership_3 v (by simp [Finsupp.weight_single, elimInProof_67, hvImpl])

omit [Fact p.Prime] in
private theorem aevalIdentity_689 (l : Fin s) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_8 p K s n) 1 m (aevalIdentity p _ (ExplicitBoundsCarrier_2 K n (Fin s)) (some l)) :=
  univGt _ (some l) m fun v hvImpl => mvPolynomialMembership_3 v
    (by simp [Finsupp.weight_single, elimInProof_67, hvImpl, depInProof_2])

private theorem wittVectorGt_3 (w : WittVector p (ExplicitBoundsCarrier_2 K n (Fin s))) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_7 p K s n) 0 m
      (WittVector.map (C : ExplicitBoundsCarrier_2 K n (Fin s) →+* ExplicitBoundsCarrier_12 K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittVectorDegrees.mvPolynomialMembership _ _

private theorem wittVectorAevalIdentity_9 (l : Fin s) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_8 p K s n) 1 m
      (WittVector.map (C : ExplicitBoundsCarrier_2 K n (Fin s) →+* ExplicitBoundsCarrier_12 K s n) (aevalIdentity p _ K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine mvPolynomialMembership_4 _ ?_
  by_cases hj : j < n
  · have hc : (aevalIdentity p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalIdentity, hj]
    rw [hc]
    exact WittVectorDegrees.mvPolynomialMembership_2 (depInProof_2 p) _
  · have hc : (aevalIdentity p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [aevalIdentity, hj]
    rw [hc]
    exact zero_mem _

theorem submoduleDepMembership_15 (hn : 0 < n) {A : ExplicitBoundsCarrier_2 K n (Option (Fin s))} {c : ℕ}
    (hA : A ∈ submoduleDep p _ K 1 c) : ev K _ (commonInProof p K s n) A ∈ submoduleDep p _ K 1 c := by
  refine fMemSubmoduleDep hn ?_ le_rfl
  unfold ev
  refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport _ (WittVectorDegrees.monotoneMvPolynomial _) (fun a => ?_) (depInProof_2 p) _ _ A (fun v _ => ?_)
    fun a ha => finsuppLePow hn (depIffSupport.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WittVectorDegrees.mvPolynomialMembership _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      change (1 : WittVector p (ExplicitBoundsCarrier_2 K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WittVectorDegrees.monotoneMvPolynomial _ (by simp [depInProof_2]) (WittVectorDegrees.mvPolynomialInProof_14 K (depInProof_2 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      change (aevalIdentity p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (aevalIdentity p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalIdentity, hj]
      rw [hc]
      exact WittVectorDegrees.mvPolynomialMembership_2 (depInProof_2 p) _

theorem grpOverIdentity_30 (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (commonInProof p K s n) (grpOver p (fun _ : Option (Fin s) => n) K f) =
      grpOver p (fun _ : Fin s => n) K (mvPolynomialPolynomial_5 K s f) := by
  have h : (ev K _ (commonInProof p K s n)).comp (grpOver p (fun _ : Option (Fin s) => n) K) =
      (grpOver p (fun _ : Fin s => n) K).comp (mvPolynomialPolynomial_5 K s) := by
    refine algHom_ext fun o => ?_
    have hvImpl : (aevalIdentity p (fun _ : Option (Fin s) => n) K o).coeff 0 =
        X (FinsuppWeightTheory.numberFieldEqOne (fun _ => hn) o) :=
      FinsuppWeightTheory.aevalIdentityEqZero (p := p) (A := K) (FinsuppWeightTheory.numberFieldEqOne (fun _ => hn) o)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, grpOver, aeval_X, map_pow, hvImpl, depEqCoeff]
    cases o <;> simp [FinsuppWeightTheory.numberFieldEqOne, commonInProof, mvPolynomialPolynomial_5, grpOver]
  exact DFunLike.congr_fun h f

private theorem polynomialIdentity_178 (f : MvPolynomial (Option (Fin s)) K) :
    mvPolynomialPolynomial_5 K s f =
      Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : mvPolynomialPolynomial_5 K s =
      ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars
        K).comp (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [mvPolynomialPolynomial_5, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

private theorem coeffEqOptionEquivLeft (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (mvPolynomialPolynomial_5 K s f).coeff m =
      ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [polynomialIdentity_178, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

private theorem finsuppIdentity_48 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fintype.sum_option, Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem valueNeZero_247 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) : mvPolynomialPolynomial_5 K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (mvPolynomialPolynomial_5 K s f).coeff a.some = 0 := by simp [hz]
  rw [coeffEqOptionEquivLeft, Finset.sum_eq_single (a none)] at hc
  · rw [hae] at hc
    exact ha hc
  · intro i _ hi
    by_contra hNeInProof
    have h1 := hf hNeInProof
    have h2 := hf ha
    rw [← hae, finsuppIdentity_48] at h2
    rw [finsuppIdentity_48] at h1
    omega
  · intro hnot
    have h3 : ((optionEquivLeft K (Fin s) f).coeff (a none)).coeff a.some =
        f.coeff (a.some.optionElim (a none)) := by simp [optionEquivLeft_coeff_coeff]
    rw [← h3, Polynomial.notMem_support_iff.1 hnot]
    simp

theorem totalDegreeBound_23 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : (mvPolynomialPolynomial_5 K s f).totalDegree ≤ δ := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (coeffEqOptionEquivLeft f m ▸ mem_support_iff.1 hm)
  have h1 := hf hi
  rw [finsuppIdentity_48] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem finsuppBound_4 {k : ℕ} {Q : ExplicitBoundsCarrier_2 K n (Fin s)}
    {Qs : ExplicitBoundsCarrier_2 K n (Option (Fin s))}
    (hclImpl : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs =
        (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n) :
    ∃ (t : Finset (ProjectiveVarietiesCondition fun _ : Fin s => n))
      (c : (ProjectiveVarietiesCondition fun _ : Fin s => n) → ExplicitBoundsCarrier_2 K n (Fin s)),
      ev K _ (commonInProof p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (depInProof_2 p) J ≤ Finsupp.weight (depInProof_2 p) I ∧
        c J ∈ (WittVectorDegrees.mvPolynomialInProof_14 K (depInProof_2 p)).F (Finsupp.weight (depInProof_2 p) J) := by
  classical
  obtain ⟨M, hI⟩ : ∃ M : ℕ, Finsupp.weight (depInProof_2 p) I < M + 1 :=
    ⟨(Finsupp.weight (depInProof_2 p) I).toNat, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Pt p (Option (Fin s)) (ExplicitBoundsCarrier_12 K s n), e = aevalIdentity p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Pt p (Fin s) (ExplicitBoundsCarrier_12 K s n), z = Pt.map C (aevalIdentity p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (ExplicitBoundsCarrier_12 K s n),
      u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (ExplicitBoundsCarrier_12 K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Pt p (Fin s) (ExplicitBoundsCarrier_12 K s n),
      y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, hptImpl⟩ : ∃ pt : Pt p (Option (Fin s)) (ExplicitBoundsCarrier_12 K s n),
      pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (mvPolynomialDep_7 p K s n).F := WittVectorDegrees.monotoneMvPolynomial _
  have he1 (o) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_7 p K s n) (-1) (n - 1) (e o) := he ▸ aevalIdentity_700 o _
  have hz0Impl (j) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_7 p K s n) 0 (n - 1) (z j) := hz ▸ wittVectorGt_3 _ _
  have hSubEqBy_2 : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_8 p K s n) 0 (n - 1) (e none) := he ▸ aevalIdentity_680 _
  have hSubIdentity_4 (j) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_8 p K s n) 1 (n - 1) (e (some j)) :=
    he ▸ aevalIdentity_689 j _
  have hzJ (j) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_8 p K s n) 1 (n - 1) (z j) := hz ▸ wittVectorAevalIdentity_9 j _
  have hu1 : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_7 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i _ => WittVectorDegrees.AnalyticAtCondition.mono m1 ((he1 none).existsCharZeroIsAlgClosed.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_7 p K s n) 0 (n - 1) u := by
    have h := (WittVectorDegrees.AnalyticAtCondition.ackMembership (Φ := mvPolynomialDep_7 p K s n) (m := n - 1)).add
      (hu1.mono m1 (by norm_num))
    rwa [add_sub_cancel] at h
  have huJ : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_8 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WittVectorDegrees.AnalyticAtCondition.mprInProof fun i _ => (hSubEqBy_2.existsCharZeroIsAlgClosed.pow i).of_eqImpl (mul_zero _)
  have hxJ : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_8 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WittVectorDegrees.AnalyticAtCondition.ackMembership (Φ := mvPolynomialDep_8 p K s n) (m := n - 1)).add hSubEqBy_2
  have hOneBound_22 (j) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_7 p K s n) (-1) (n - 1) ((y - z) j) := by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((hz0Impl j).mul hu1).of_eqImpl (by norm_num)).add
      (((he1 (some j)).mul hu0).of_eqImpl (by norm_num))
  have hSubIdentity_10 (j) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_8 p K s n) 1 (n - 1) ((y - z) j) := by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (hSubIdentity_4 j)).mul huJ).of_eqImpl (add_zero _)).add (hzJ j).existsCharZeroIsAlgClosed
  have hgeom : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx, ← sub_neg_eq_add 1 (e none)]
    exact geom_sum_mul_neg (-e none) (M + 1)
  obtain ⟨d, hd⟩ : ∃ d : Pt p (Option (Fin s)) (ExplicitBoundsCarrier_12 K s n),
      d = Pt.map C (commonInProof p K s n) + e - pt := ⟨_, rfl⟩
  have isIntegralInProof_188 (o) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_7 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, hptImpl, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, Pt.map,
          commonInProof, map_one]
        ring
      rw [h0]
      exact WittVectorDegrees.AnalyticAtCondition.aevalIff
    | some j =>
      have hzjImpl : Pt.map C (commonInProof p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, hptImpl, Pi.sub_apply, Pi.add_apply, Option.elim_some, hzjImpl, hy]
        linear_combination (-(z j + e (some j))) * hgeom
      rw [h0]
      exact (((hz0Impl j).add ((he1 (some j)).mono m1 (by norm_num))).mul
        ((he1 none).existsCharZeroIsAlgClosed.pow (M + 1))).of_eqImpl (by push_cast; ring)
  have h1 : ev K _ (commonInProof p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = Pt.map C (commonInProof p K s n) + e := by rw [hd]; abel
    rw [hs, he, depIdentity_17]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have h10Impl : ev K _ d (monomial (0 : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev]
    rw [aevalIdentity_10 pt d Qs (Finset.subset_insert 0 _),
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), depEqOne,
      Module.End.one_apply, h10Impl, mul_one]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_eq_left]
    have hmem : (∑ J ∈ (insert 0 (isRelPrimeBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈
          (mvPolynomialDep_7 p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J hJImpl => ?_
      have hm := depMemFinsupp _ m1 algebraMapMembership_49 isIntegralInProof_188 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (depInProof_2 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := oneLeFinsupp (p := p) (Finset.ne_of_mem_erase hJImpl)
        nlinarith
      simpa using (mvPolynomialDep_7 p K s n).mul
        (fMembership_39 (ev K _ pt (D p K J Qs))) (m1 hle hm)
    by_contra hNeInProof
    have := finsuppBound_21 hmem (mem_support_iff.2 hNeInProof)
    push_cast at this hI
    omega
  have h4 : ev K _ y Q =
      ∑ J ∈ (isRelPrimeBind p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    conv_lhs => rw [← add_sub_cancel z y]
    rw [aevalIdentity_10 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, depIdentity_5, depEqQ]
  refine ⟨(isRelPrimeBind p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, hptImpl, hclImpl, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have hLogLeAbcStatement : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (mvPolynomialDep_8 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (mvPolynomialDep_8 p K s n).F 0 := by simpa using hxJ 0 (Nat.zero_le _)
      simpa using WittVectorDegrees.MulCompatibleAddSubgroups.pow _ (WittVectorDegrees.MulCompatibleAddSubgroups.pow _ h0 (p ^ (n - 1))) (n * k)
    have hELeJ := depMemFinsupp _ (monotoneMvPolynomial_2 (WittVectorDegrees.monotoneMvPolynomial _) _)
      algebraMapMembership_37 hSubIdentity_10 J
    have dependsOnInProof_18 := depMemFinsupp _ m1 algebraMapMembership_49 hOneBound_22 J
    have hprodJ := (mvPolynomialDep_8 p K s n).mul hLogLeAbcStatement hELeJ
    have hDepIdentity_11 := (mvPolynomialDep_7 p K s n).mul
      (fMembership_39 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) dependsOnInProof_18
    refine ⟨by linarith [finsuppBound_21 hDepIdentity_11 (mem_support_iff.2 hc)], ?_⟩
    refine WittVectorDegrees.monotoneMvPolynomial _ ?_ (mvPolynomialIffCoeff.1 hprodJ I)
    have := finsuppNonneg_4 (p := p) I
    simp only [AddMonoidHom.neg_apply]
    linarith

end affine

theorem evalIdentity_82 (hGGIndepHspanHsize : PrimeCharPCondition_47) (s n k : ℕ) (hn : 0 < n) :
    ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : ExplicitBoundsCarrier_2 K n (Fin s)), Q ≠ 0 →
        Q ∈ submoduleDep p _ K 1 k →
        ∃ (m : ℕ) (J : Fin m → ProjectiveVarietiesCondition fun _ : Fin s => n) (A : Fin m → ExplicitBoundsCarrier_2 K n (Fin s))
          (h : MvPolynomial (Fin s) K), h ≠ 0 ∧ h.totalDegree ≤ e ∧
          grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
          ∀ i, asIdealEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDep p _ K 1 e := by
  obtain ⟨κ, hκ⟩ := mvPolynomialNeIsHomogeneous_2 ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q hAevalGtElim realInProof_53 => ?_⟩
  classical
  obtain ⟨Qs, hClear, hclImpl⟩ := supportCoeff_9 hGGIndepHspanHsize p K (Fin s) n k Q hn realInProof_53
  have algebraMapInProof_167 : ev K _ (commonInProof p K s n) Qs = Q := by
    have h := hclImpl (ExplicitBoundsCarrier_2 K n (Fin s)) 1 (aevalIdentity p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h
    exact h
  have hQsNeMapZero : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← algebraMapInProof_167, h, map_zero])
  obtain ⟨h, δ, listHeightLog, hhom, hMulBound_30, valuationSubringInProof_116⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K
    (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) hQsNeMapZero hClear le_rfl
  have hspanImpl := rMemSubmodule hClear (grpOverMemSubmoduleDep (fun _ => hn) hhom) valuationSubringInProof_116
  set G : Set (ExplicitBoundsCarrier_2 K n (Fin s)) := {x | ∃ J : ProjectiveVarietiesCondition fun _ : Fin s => n,
      asIdealEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q}
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)
  have key (I : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n)
      (hI : asIdealEqP p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ)) (A)
      (hA : A ∈ submoduleDep p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ)) :
      ev K _ (commonInProof p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    have hw := finsuppLePow (p := p) (c := 2 * ((s + 1) * (n - 1))) hn (by exact_mod_cast hI)
    obtain ⟨t, c, hexpImpl, hc⟩ := finsuppBound_4 (k := k) hclImpl I
    rw [map_mul, hexpImpl, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : c J = 0
    · simp [hcJ]
    obtain ⟨hJI, hcF⟩ := hc J hcJ
    have hA' : A ∈ submoduleDep p _ K 1 (κ : ℝ) :=
      depIffSupport.2 fun a ha => (depIffSupport.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h2 := mulMemDep (fMemSubmoduleDep hn hcF (hJI.trans hw)) (submoduleDepMembership_15 hn hA')
    refine Submodule.subset_span ⟨J, (cBound_3 hn (hJI.trans hw)).trans
      (by exact_mod_cast hc0), c J * ev K _ (commonInProof p K s n) A,
      depIffSupport.2 fun a ha => (depIffSupport.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : grpOver p (fun _ : Fin s => n) K (mvPolynomialPolynomial_5 K s h) ∈ Submodule.span K G := by
    rw [← grpOverIdentity_30 hn]
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (commonInProof p K s n)).toLinearMap)).2 ?_ hspanImpl
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  choose J hJImpl A hA hgA using fun i => (g i).2
  refine ⟨m, J, fun i => f i • A i, mvPolynomialPolynomial_5 K s h, valueNeZero_247 hhom listHeightLog,
    (totalDegreeBound_23 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJImpl i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  exact Finset.sum_congr rfl fun i _ => by rw [hgA i, smul_mul_assoc]

end ExplicitBounds.WittVectorMonotoneTheory
