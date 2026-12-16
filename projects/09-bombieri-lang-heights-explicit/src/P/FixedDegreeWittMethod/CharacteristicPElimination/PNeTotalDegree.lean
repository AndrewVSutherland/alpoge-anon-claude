module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.V.WittTaylorExpansion.Affine
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section affine
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s n : ℕ}

variable (p K s n) in
def elimAevalIdentity : Pt p (Option (Fin s)) (MatrixCoeffCarrier K n (Fin s)) := fun o => o.elim 1 (aevalIdentity p _ K)

variable (K s n) in
abbrev ArithmeticTaylorExpansionCarrier : Type := idealMvPowerSeries (MatrixCoeffCarrier K n (Fin s)) fun _ : Option (Fin s) => n

variable (p K s n) in
abbrev depInProof_76 : WittVectorDegrees.MulCompatibleAddSubgroups (ArithmeticTaylorExpansionCarrier K s n) := WittVectorDegrees.mvPolynomialInProof_14 _ fun v => -depInProof_2 p v

variable (p K s n) in
abbrev mvPolynomialDep_3 : WittVectorDegrees.MulCompatibleAddSubgroups (ArithmeticTaylorExpansionCarrier K s n) :=
  mvPolynomialInProof_29 K (depInProof_2 p) fun v : elimInr (fun _ : Option (Fin s) => n) =>
    if v.1.1 = none then 0 else depInProof_2 p v

variable (K s) in
def pNeTotalDegree : MvPolynomial (Option (Fin s)) K →ₐ[K] MvPolynomial (Fin s) K := aeval fun o => o.elim 1 X

theorem finsuppIdentity_90 {ι : Type} {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v => -depInProof_2 p v) a = -Finsupp.weight (depInProof_2 p) a := by
  have h := finsuppIdentity_19 (-1) (depInProof_2 p) a
  simp only [neg_one_mul] at h
  exact h

theorem fMemDep_2 (f : ArithmeticTaylorExpansionCarrier K s n) : f ∈ (depInProof_76 p K s n).F 0 := by
  refine WittVectorDegrees.mvPolynomialIffSupport.2 fun a _ => ?_
  rw [finsuppIdentity_90]
  linarith [finsuppNonneg (p := p) a]

theorem finsuppBound_13 {f : ArithmeticTaylorExpansionCarrier K s n} {x : ℤ} (hf : f ∈ (depInProof_76 p K s n).F x)
    {a : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n} (ha : a ∈ f.support) : -x ≤ Finsupp.weight (depInProof_2 p) a := by
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 hf a ha
  rw [finsuppIdentity_90] at h1
  linarith

theorem algebraMapMemDep_3 (c : K) : algebraMap K (ArithmeticTaylorExpansionCarrier K s n) c ∈ (depInProof_76 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply]
  exact WittVectorDegrees.mvPolynomialMembership _ _

theorem algebraMapMembership_26 (c : K) : algebraMap K (ArithmeticTaylorExpansionCarrier K s n) c ∈ (mvPolynomialDep_3 p K s n).F 0 := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  exact mvPolynomialMembership_4 (WittVectorDegrees.mvPolynomialMembership _ _)

theorem depGt_6 (o : Option (Fin s)) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_76 p K s n) (-1) m (aevalIdentity p (fun _ : Option (Fin s) => n) (MatrixCoeffCarrier K n (Fin s)) o) :=
  univGt _ o m fun v _ => by
    rw [neg_one_mul]
    exact WittVectorDegrees.mvPolynomialMembership_2 _ v

theorem aevalIdentityGt_5 (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_3 p K s n) 0 m (aevalIdentity p (fun _ : Option (Fin s) => n) (MatrixCoeffCarrier K n (Fin s)) none) :=
  univGt _ none m fun v hvImpl => by
    have h := mvPolynomialMembership_3 (K := K) (wz := depInProof_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : elimInr (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else depInProof_2 p v) v
    simp only [hvImpl, if_true] at h
    rw [zero_mul]
    exact h

theorem aevalIdentityGt_8 (l : Fin s) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_3 p K s n) 1 m (aevalIdentity p (fun _ : Option (Fin s) => n) (MatrixCoeffCarrier K n (Fin s)) (some l)) :=
  univGt _ (some l) m fun v hvImpl => by
    have h := mvPolynomialMembership_3 (K := K) (wz := depInProof_2 (dep := fun _ : Fin s => n) p)
      (ws := fun v : elimInr (fun _ : Option (Fin s) => n) => if v.1.1 = none then 0 else depInProof_2 p v) v
    simp only [hvImpl, reduceCtorEq, if_false] at h
    rw [one_mul]
    exact h

theorem depWittVector_4 (w : WittVector p (MatrixCoeffCarrier K n (Fin s))) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_76 p K s n) 0 m (WittVector.map (C : MatrixCoeffCarrier K n (Fin s) →+* ArithmeticTaylorExpansionCarrier K s n) w) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittVectorDegrees.mvPolynomialMembership _ _

theorem wittVectorGt_9 (l : Fin s) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_3 p K s n) 1 m
      (WittVector.map (C : MatrixCoeffCarrier K n (Fin s) →+* ArithmeticTaylorExpansionCarrier K s n) (aevalIdentity p (fun _ : Fin s => n) K l)) := by
  intro j _
  rw [WittVector.map_coeff, one_mul]
  refine mvPolynomialMembership_4 ?_
  by_cases hj : j < n
  · have hc : (aevalIdentity p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalIdentity, hj]
    rw [hc]
    exact WittVectorDegrees.mvPolynomialMembership_2 (depInProof_2 p) _
  · have hc : (aevalIdentity p (fun _ : Fin s => n) K l).coeff j = 0 := by simp [aevalIdentity, hj]
    rw [hc]
    exact zero_mem _

theorem submoduleDepMembership_5 (hn : 0 < n) {A : MatrixCoeffCarrier K n (Option (Fin s))} {c : ℕ} (hA : A ∈ submoduleDep p _ K 1 c) :
    ev K _ (elimAevalIdentity p K s n) A ∈ submoduleDep p _ K 1 c := by
  refine fMemSubmoduleDep hn ?_ le_rfl
  unfold ev
  refine WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialLeSupport _ (WittVectorDegrees.monotoneMvPolynomial _) (fun a => ?_) (depInProof_2 p) _ _ A (fun v _ => ?_)
    fun a ha => finsuppLePow hn (depIffSupport.1 hA a ha)
  · rw [MvPolynomial.algebraMap_eq]
    exact WittVectorDegrees.mvPolynomialMembership _ _
  · rcases v with ⟨⟨o, j⟩, hj⟩
    cases o with
    | none =>
      show (1 : WittVector p (MatrixCoeffCarrier K n (Fin s))).coeff j ∈ _
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [WittVector.one_coeff_zero]
        exact WittVectorDegrees.monotoneMvPolynomial _ (by simp [depInProof_2]) (WittVectorDegrees.mvPolynomialInProof_14 K (depInProof_2 p)).one
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    | some l =>
      show (aevalIdentity p (fun _ : Fin s => n) K l).coeff j ∈ _
      have hc : (aevalIdentity p (fun _ : Fin s => n) K l).coeff j = X ⟨(l, j), hj⟩ := by simp [aevalIdentity, hj]
      rw [hc]
      exact WittVectorDegrees.mvPolynomialMembership_2 (depInProof_2 p) _

theorem grpOverIdentity_9 (hn : 0 < n) (f : MvPolynomial (Option (Fin s)) K) :
    ev K _ (elimAevalIdentity p K s n) (grpOver p (fun _ : Option (Fin s) => n) K f) =
      grpOver p (fun _ : Fin s => n) K (pNeTotalDegree K s f) := by
  have h : (ev K _ (elimAevalIdentity p K s n)).comp (grpOver p (fun _ : Option (Fin s) => n) K) =
      (grpOver p (fun _ : Fin s => n) K).comp (pNeTotalDegree K s) := by
    refine algHom_ext fun o => ?_
    have hvImpl : (aevalIdentity p (fun _ : Option (Fin s) => n) K o).coeff 0 = X (FinsuppWeightTheory.numberFieldEqOne (fun _ => hn) o) := by
      rw [← FinsuppWeightTheory.aevalIdentityEqZero (p := p) (A := K) (FinsuppWeightTheory.numberFieldEqOne (fun _ => hn) o)]
      rfl
    rw [AlgHom.comp_apply, AlgHom.comp_apply, grpOver, aeval_X, map_pow, hvImpl, depEqCoeff]
    cases o with
    | none => simp [FinsuppWeightTheory.numberFieldEqOne, elimAevalIdentity, pNeTotalDegree]
    | some l => simp [FinsuppWeightTheory.numberFieldEqOne, elimAevalIdentity, pNeTotalDegree, grpOver]
  exact DFunLike.congr_fun h f

theorem polynomialIdentity_90 (f : MvPolynomial (Option (Fin s)) K) :
    pNeTotalDegree K s f = Polynomial.aeval (1 : MvPolynomial (Fin s) K) (optionEquivLeft K (Fin s) f) := by
  have h : pNeTotalDegree K s = ((Polynomial.aeval (R := MvPolynomial (Fin s) K) (1 : MvPolynomial (Fin s) K)).restrictScalars K).comp
      (optionEquivLeft K (Fin s)).toAlgHom := by
    refine algHom_ext fun o => ?_
    cases o <;> simp [pNeTotalDegree, optionEquivLeft_apply]
  rw [h, AlgHom.comp_apply]
  rfl

theorem coeffEqOptionEquivLeft_2 (f : MvPolynomial (Option (Fin s)) K) (m : Fin s →₀ ℕ) :
    (pNeTotalDegree K s f).coeff m = ∑ i ∈ (optionEquivLeft K (Fin s) f).support, f.coeff (m.optionElim i) := by
  rw [polynomialIdentity_90, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [optionEquivLeft_coeff_coeff]

theorem finsuppIdentity_48 (d : Fin s →₀ ℕ) (i : ℕ) :
    Finsupp.weight 1 (d.optionElim i) = i + Finsupp.weight 1 d := by
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option,
    Finsupp.optionElim_apply_none]
  simp only [Finsupp.optionElim_apply_some]

theorem aevalNeZero_7 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) (h0 : f ≠ 0) :
    pNeTotalDegree K s f ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero h0
  have hae : a.some.optionElim (a none) = a := Finsupp.optionElim_some a
  intro hz
  have hc : (pNeTotalDegree K s f).coeff a.some = 0 := by simp [hz]
  rw [coeffEqOptionEquivLeft_2] at hc
  rw [Finset.sum_eq_single (a none)] at hc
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
    rw [← h3, Polynomial.notMem_support_iff.1 hnot] <;> simp

theorem totalDegreeBound_7 {f : MvPolynomial (Option (Fin s)) K} {δ : ℕ} (hf : f.IsHomogeneous δ) :
    (pNeTotalDegree K s f).totalDegree ≤ δ := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hc := mem_support_iff.1 hm
  rw [coeffEqOptionEquivLeft_2] at hc
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have h1 := hf hi
  rw [finsuppIdentity_48] at h1
  have h2 : (m.sum fun _ e => e) = Finsupp.weight 1 m := by simp [Finsupp.weight_apply]
  omega

theorem finsuppBound_4 {k N : ℕ} (hN : 0 < N) {Q : MatrixCoeffCarrier K n (Fin s)} {Qs : MatrixCoeffCarrier K n (Option (Fin s))}
    (hclImpl : ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p (Fin s) S),
      ev K _ (fun o : Option (Fin s) => o.elim 1 y * x) Qs = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y Q)
    (I : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n) (hI : Finsupp.weight (depInProof_2 p) I < N) :
    ∃ (t : Finset (ProjectiveVarietiesCondition fun _ : Fin s => n)) (c : (ProjectiveVarietiesCondition fun _ : Fin s => n) → MatrixCoeffCarrier K n (Fin s)),
      ev K _ (elimAevalIdentity p K s n) (D p K I Qs) = ∑ J ∈ t, c J * D p K J Q ∧
      ∀ J, c J ≠ 0 → Finsupp.weight (depInProof_2 p) J ≤ Finsupp.weight (depInProof_2 p) I ∧
        c J ∈ (WittVectorDegrees.mvPolynomialInProof_14 K (depInProof_2 p)).F (Finsupp.weight (depInProof_2 p) J) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Pt p (Option (Fin s)) (ArithmeticTaylorExpansionCarrier K s n), e = aevalIdentity p _ _ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : Pt p (Fin s) (ArithmeticTaylorExpansionCarrier K s n), z = Pt.map C (aevalIdentity p _ K) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : WittVector p (ArithmeticTaylorExpansionCarrier K s n), u = ∑ i ∈ Finset.range (M + 1), (-e none) ^ i :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : WittVector p (ArithmeticTaylorExpansionCarrier K s n), x = 1 + e none := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Pt p (Fin s) (ArithmeticTaylorExpansionCarrier K s n), y = fun j => (z j + e (some j)) * u := ⟨_, rfl⟩
  obtain ⟨pt, hptImpl⟩ : ∃ pt : Pt p (Option (Fin s)) (ArithmeticTaylorExpansionCarrier K s n), pt = fun o => o.elim 1 y * x := ⟨_, rfl⟩
  have m1 : Monotone (depInProof_76 p K s n).F := WittVectorDegrees.monotoneMvPolynomial _
  have he1 : ∀ o, WittVectorDegrees.AnalyticAtCondition (depInProof_76 p K s n) (-1) (n - 1) (e o) := fun o => by
    rw [he]; exact depGt_6 o _
  have hz0Impl : ∀ j, WittVectorDegrees.AnalyticAtCondition (depInProof_76 p K s n) 0 (n - 1) (z j) := fun j => by
    rw [hz]; exact depWittVector_4 _ _
  have hSubEqBy_2 : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_3 p K s n) 0 (n - 1) (e none) := by
    rw [he]; exact aevalIdentityGt_5 _
  have hSubIdentity_4 : ∀ j, WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_3 p K s n) 1 (n - 1) (e (some j)) := fun j => by
    rw [he]; exact aevalIdentityGt_8 j _
  have hzJ : ∀ j, WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_3 p K s n) 1 (n - 1) (z j) := fun j => by
    rw [hz]; exact wittVectorGt_9 j _
  have hu1 : WittVectorDegrees.AnalyticAtCondition (depInProof_76 p K s n) (-1) (n - 1) (u - 1) := by
    rw [hu, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun i _ => WittVectorDegrees.AnalyticAtCondition.mono m1 ((he1 none).existsCharZeroIsAlgClosed.pow (i + 1)) ?_
    have : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    push_cast
    linarith
  have hu0 : WittVectorDegrees.AnalyticAtCondition (depInProof_76 p K s n) 0 (n - 1) u := by
    have h := (WittVectorDegrees.AnalyticAtCondition.ackMembership (Φ := depInProof_76 p K s n) (m := n - 1)).add (hu1.mono m1 (by norm_num))
    have h2 : (1 : WittVector p (ArithmeticTaylorExpansionCarrier K s n)) + (u - 1) = u := by ring
    rwa [h2] at h
  have huJ : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_3 p K s n) 0 (n - 1) u := by
    rw [hu]
    exact WittVectorDegrees.AnalyticAtCondition.mprInProof fun i _ => (hSubEqBy_2.existsCharZeroIsAlgClosed.pow i).of_eqImpl (mul_zero _)
  have hxJ : WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_3 p K s n) 0 (n - 1) x := by
    rw [hx]
    exact (WittVectorDegrees.AnalyticAtCondition.ackMembership (Φ := mvPolynomialDep_3 p K s n) (m := n - 1)).add hSubEqBy_2
  have hOneBound_22 : ∀ j, WittVectorDegrees.AnalyticAtCondition (depInProof_76 p K s n) (-1) (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = z j * (u - 1) + e (some j) * u := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact (((hz0Impl j).mul hu1).of_eqImpl (by norm_num)).add (((he1 (some j)).mul hu0).of_eqImpl (by norm_num))
  have hSubIdentity_10 : ∀ j, WittVectorDegrees.AnalyticAtCondition (mvPolynomialDep_3 p K s n) 1 (n - 1) ((y - z) j) := fun j => by
    have h : (y - z) j = (z j + e (some j)) * u + -z j := by
      simp only [Pi.sub_apply, hy]
      ring
    rw [h]
    exact ((((hzJ j).add (hSubIdentity_4 j)).mul huJ).of_eqImpl (add_zero _)).add (hzJ j).existsCharZeroIsAlgClosed
  have hgeom : u * x = 1 - (-e none) ^ (M + 1) := by
    rw [hu, hx]
    have h := geom_sum_mul_neg (-e none) (M + 1)
    rwa [sub_neg_eq_add] at h
  obtain ⟨d, hd⟩ : ∃ d : Pt p (Option (Fin s)) (ArithmeticTaylorExpansionCarrier K s n), d = Pt.map C (elimAevalIdentity p K s n) + e - pt :=
    ⟨_, rfl⟩
  have isIntegralInProof_188 : ∀ o, WittVectorDegrees.AnalyticAtCondition (depInProof_76 p K s n) (-((M + 1 : ℕ) : ℤ)) (n - 1) (d o) := by
    intro o
    cases o with
    | none =>
      have h0 : d none = 0 := by
        simp only [hd, hptImpl, hx, Pi.sub_apply, Pi.add_apply, Option.elim_none, one_mul, Pt.map, elimAevalIdentity, map_one]
        ring
      rw [h0]
      exact WittVectorDegrees.AnalyticAtCondition.aevalIff
    | some j =>
      have hzjImpl : Pt.map C (elimAevalIdentity p K s n) (some j) = z j := by rw [hz]; rfl
      have h0 : d (some j) = (z j + e (some j)) * (-e none) ^ (M + 1) := by
        simp only [hd, hptImpl, Pi.sub_apply, Pi.add_apply, Option.elim_some, hzjImpl, hy]
        linear_combination (-(z j + e (some j))) * hgeom
      rw [h0]
      exact (((hz0Impl j).add ((he1 (some j)).mono m1 (by norm_num))).mul ((he1 none).existsCharZeroIsAlgClosed.pow (M + 1))).of_eqImpl
        (by push_cast; ring)
  have h1 : ev K _ (elimAevalIdentity p K s n) (D p K I Qs) = (ev K _ (pt + d) Qs).coeff I := by
    have hs : pt + d = Pt.map C (elimAevalIdentity p K s n) + e := by rw [hd]; abel
    rw [hs, he, depIdentity_17]
  have h2 : (ev K _ (pt + d) Qs).coeff I = (ev K _ pt Qs).coeff I := by
    have hs : (isRelPrimeBind p _ K Qs).support ⊆ insert 0 (isRelPrimeBind p _ K Qs).support := Finset.subset_insert _ _
    have h10Impl : ev K _ d (monomial (0 : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n) (1 : K)) = 1 := by
      simp [ev, aeval_monomial]
    rw [aevalIdentity_10 pt d Qs hs, ← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _), MvPolynomial.coeff_add, depEqOne,
      Module.End.one_apply, h10Impl, mul_one]
    have hmem : (∑ J ∈ (insert 0 (isRelPrimeBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)) ∈ (depInProof_76 p K s n).F (-((M + 1 : ℕ) : ℤ)) := by
      refine sum_mem fun J hJImpl => ?_
      have hm := depMemFinsupp (depInProof_76 p K s n) m1 algebraMapMemDep_3 isIntegralInProof_188 J
      have hle : -((M + 1 : ℕ) : ℤ) * Finsupp.weight (depInProof_2 p) J ≤ -((M + 1 : ℕ) : ℤ) := by
        have := oneLeFinsupp (p := p) (Finset.ne_of_mem_erase hJImpl)
        nlinarith
      have h := (depInProof_76 p K s n).mul (fMemDep_2 (ev K _ pt (D p K J Qs))) (m1 hle hm)
      rwa [zero_add] at h
    have hz0Impl : (∑ J ∈ (insert 0 (isRelPrimeBind p _ K Qs).support).erase 0,
        ev K _ pt (D p K J Qs) * ev K _ d (monomial J 1)).coeff I = 0 := by
      by_contra hNeInProof
      have := finsuppBound_13 hmem (mem_support_iff.2 hNeInProof)
      push_cast at this hI
      omega
    rw [hz0Impl, add_zero]
  have h4 : ev K _ y Q = ∑ J ∈ (isRelPrimeBind p _ K Q).support, C (D p K J Q) * ev K _ (y - z) (monomial J 1) := by
    have hyz : y = z + (y - z) := by abel
    conv_lhs => rw [hyz]
    rw [aevalIdentity_10 z (y - z) Q subset_rfl]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [hz, depIdentity_5, depEqQ]
  refine ⟨(isRelPrimeBind p _ K Q).support,
    fun J => ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ (y - z) (monomial J 1)).coeff I, ?_, ?_⟩
  · rw [h1, h2, hptImpl, hclImpl, h4, Finset.mul_sum, coeff_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_left_comm, coeff_C_mul, mul_comm]
  · intro J hc
    have hLogLeAbcStatement : (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) ∈ (mvPolynomialDep_3 p K s n).F 0 := by
      have h0 : x.coeff 0 ∈ (mvPolynomialDep_3 p K s n).F 0 := by
        have := hxJ 0 (Nat.zero_le _)
        rwa [zero_mul] at this
      have := WittVectorDegrees.MulCompatibleAddSubgroups.pow _ (WittVectorDegrees.MulCompatibleAddSubgroups.pow _ h0 (p ^ (n - 1))) (n * k)
      rwa [mul_zero, mul_zero] at this
    have hELeJ := depMemFinsupp (mvPolynomialDep_3 p K s n) monotoneMvPolynomial_2 algebraMapMembership_26 hSubIdentity_10 J
    have dependsOnInProof_18 := depMemFinsupp (depInProof_76 p K s n) m1 algebraMapMemDep_3 hOneBound_22 J
    have hprodJ := (mvPolynomialDep_3 p K s n).mul hLogLeAbcStatement hELeJ
    have hDepIdentity_11 := (depInProof_76 p K s n).mul (fMemDep_2 ((x.coeff 0 ^ p ^ (n - 1)) ^ (n * k))) dependsOnInProof_18
    refine ⟨?_, ?_⟩
    · have := finsuppBound_13 hDepIdentity_11 (mem_support_iff.2 hc)
      linarith
    · have hc' := hprodJ I
      refine WittVectorDegrees.monotoneMvPolynomial _ ?_ hc'
      have : 0 ≤ Finsupp.weight (fun v : elimInr (fun _ : Option (Fin s) => n) =>
          if v.1.1 = none then 0 else depInProof_2 p v) I := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        exact Finset.sum_nonneg fun v _ => by
          split_ifs <;> simp only [depInProof_2, nsmul_eq_mul] <;> positivity
      linarith

end affine

end Arithmetic.V.WittTaylorExpansion.Affine

namespace Arithmetic.V.WittTaylorExpansion
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.WittTaylorExpansion.ToAlgHomApplyCoeToAlgHomTheory Arithmetic.V.WittTaylorExpansion.Affine
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

theorem clearInProof : ArithmeticTaylorExpansionCondition_5 := by
  intro clear s n k hn
  obtain ⟨κ, hκ⟩ := mvPolynomialNeIsHomogeneous_2 ((s + 1) * (n - 1)) (n * k)
  refine ⟨κ + 2 * (s + 1) * n, fun p _ hp K _ _ _ Q hAevalGtElim realInProof_53 => ?_⟩
  classical
  obtain ⟨Qs, hClear, hclImpl⟩ := clear p K (Fin s) n k Q hn realInProof_53
  have algebraMapInProof_167 : ev K _ (elimAevalIdentity p K s n) Qs = Q := by
    have h1 := hclImpl (MatrixCoeffCarrier K n (Fin s)) 1 (aevalIdentity p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h1
    exact h1
  have hQsNeMapZero : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← algebraMapInProof_167, h, map_zero])
  obtain ⟨h, δ, listHeightLog, hhom, hMulBound_30, valuationSubringInProof_116⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) hQsNeMapZero hClear le_rfl
  have hspanImpl := rMemSubmodule hClear (grpOverMemSubmoduleDep (fun _ => hn) hhom) valuationSubringInProof_116
  obtain ⟨G, hG⟩ : ∃ G : Set (MatrixCoeffCarrier K n (Fin s)), G = {x | ∃ J : ProjectiveVarietiesCondition fun _ : Fin s => n,
      asIdealEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : ProjectiveVarietiesCondition fun _ : Option (Fin s) => n, asIdealEqP p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ submoduleDep p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (elimAevalIdentity p K s n) (D p K I Qs * A) ∈ Submodule.span K G := by
    intro I hI A hA
    have hI' : asIdealEqP p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := finsuppLePow (p := p) hn hI'
    obtain ⟨t, c, hexpImpl, hc⟩ := finsuppBound_4 (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) hclImpl I (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexpImpl, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : c J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J hcJ
    have hA' : A ∈ submoduleDep p _ K 1 (κ : ℝ) := depIffSupport.2 fun a ha => (depIffSupport.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h1 : c J ∈ submoduleDep p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := fMemSubmoduleDep hn hcF (hJI.trans hw)
    have h2 := mulMemDep h1 (submoduleDepMembership_5 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (cBound_3 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (elimAevalIdentity p K s n) A, depIffSupport.2 fun a ha => (depIffSupport.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (elimAevalIdentity p K s n) (grpOver p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K G := by
    refine (Submodule.span_le
      (p := (Submodule.span K G).comap (ev K _ (elimAevalIdentity p K s n)).toLinearMap)).2 ?_ hspanImpl
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [grpOverIdentity_9 hn] at hσ
  subst hG
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : ProjectiveVarietiesCondition fun _ : Fin s => n, asIdealEqP p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDep p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : MatrixCoeffCarrier K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J hJImpl A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, pNeTotalDegree K s h, aevalNeZero_7 hhom listHeightLog,
    (totalDegreeBound_7 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJImpl i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end Arithmetic.V.WittTaylorExpansion
