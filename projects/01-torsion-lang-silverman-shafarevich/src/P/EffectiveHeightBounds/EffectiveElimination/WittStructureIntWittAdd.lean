module
public import P.EffectiveHeightBounds.PrimrecPolynomials.IsPoint

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

namespace DependentFrobeniusDefTheory

variable {ι : Type}

def elimInr_2 (l : ι) : elimInr (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

def elimInr_22 (l : ι) : elimInr (fun _ : ι => 2) := ⟨(l, 1), by norm_num⟩

def mvPolynomialInProof_201 (K : Type) [CommRing K] :
    MvPolynomial ι K →ₐ[K] idealMvPowerSeries K (fun _ : ι => 2) :=
  aeval fun l => X (elimInr_2 l)

def mvPolynomialInProof_160 (K : Type) [CommRing K] :
    MvPolynomial ι (MvPolynomial ι K) →+* idealMvPowerSeries K (fun _ : ι => 2) :=
  eval₂Hom (mvPolynomialInProof_201 K).toRingHom fun l => X (elimInr_22 l)

def modularFormInProof_6 (K : Type) [CommRing K] (m : ι →₀ ℕ) : idealMvPowerSeries K (fun _ : ι => 2) :=
  m.prod fun l e => X (elimInr_22 l) ^ e

variable (p : ℕ) [Fact p.Prime]

theorem mvPolynomialLeTotalDegree {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (q : MvPolynomial ι R) : (map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem qMemDep {p : ℕ} [Fact p.Prime] {ι : Type} {K : Type} [CommRing K] {γ γ' : ℝ}
    {Q : idealMvPowerSeries K (fun _ : ι => 2)} (hQ : Q ∈ submoduleDep p (fun _ : ι => 2) K 1 γ) (h : γ ≤ γ') :
    Q ∈ submoduleDep p (fun _ : ι => 2) K 1 γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem mvPolynomialEqRename_4 (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    mvPolynomialInProof_201 K f = rename elimInr_2 f := by
  have h : mvPolynomialInProof_201 K = (rename elimInr_2 : MvPolynomial ι K →ₐ[K] _) :=
    algHom_ext fun l => by simp [mvPolynomialInProof_201]
  rw [h]

theorem elimInrGt_6 :
    Function.Injective (elimInr_2 : ι → elimInr (fun _ : ι => 2)) := fun l l' h => by
  simpa [elimInr_2] using congrArg (fun v : elimInr (fun _ : ι => 2) => v.1.1) h

theorem mvPolynomialMemSubmoduleDep_2 (K : Type) [CommRing K] (f : MvPolynomial ι K) :
    mvPolynomialInProof_201 K f ∈ submoduleDep p (fun _ : ι => 2) K 1 (f.totalDegree / p) := by
  classical
  rw [depIffSupport]
  intro a ha
  rw [mvPolynomialEqRename_4, support_rename_of_injective elimInrGt_6] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hdegImpl : asIdealEqP p 1 (Finsupp.mapDomain elimInr_2 b) = (b.degree : ℝ) / p := by
    simp only [asIdealEqP, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_smul])]
    simp only [elimInr_2, natDegreeBound, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finsupp.degree_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    field_simp
    ring
  rw [hdegImpl]
  gcongr
  exact_mod_cast le_totalDegree hb

theorem elimInrMemSubmoduleDep_4 (K : Type) [CommRing K] (l : ι) :
    (X (elimInr_22 l) : idealMvPowerSeries K (fun _ : ι => 2)) ∈ submoduleDep p (fun _ : ι => 2) K 1 1 := by
  rw [depIffSupport]
  intro a ha
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  classical
  rw [X, support_monomial] at ha
  split_ifs at ha with h
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp only [asIdealEqP, Finsupp.weight_apply]
    rw [Finsupp.sum_single_index (by simp)]
    simp [natDegreeBound, elimInr_22, hp0]

theorem depMembership_2 (K : Type) [CommRing K] :
    (1 : idealMvPowerSeries K (fun _ : ι => 2)) ∈ submoduleDep p (fun _ : ι => 2) K 1 0 := by
  rw [depIffSupport]
  intro a ha
  classical
  rw [← C_1, support_C] at ha
  split_ifs at ha
  · exact absurd ha (Finset.notMem_empty _)
  · rw [Finset.mem_singleton] at ha
    subst ha
    simp [asIdealEqP]

theorem modularFormMemSubmoduleDep (K : Type) [CommRing K] (m : ι →₀ ℕ) :
    modularFormInProof_6 K m ∈ submoduleDep p (fun _ : ι => 2) K 1 m.degree := by
  classical
  have key : ∀ s : Finset ι, ∏ l ∈ s, (X (elimInr_22 l) : idealMvPowerSeries K (fun _ : ι => 2)) ^ m l ∈
      submoduleDep p (fun _ : ι => 2) K 1 (∑ l ∈ s, (m l : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using depMembership_2 p K
    | insert l s hl ih =>
      rw [Finset.prod_insert hl, Finset.sum_insert hl]
      have h := powMemDep (elimInrMemSubmoduleDep_4 p K l) (m l)
      rw [mul_one] at h
      exact mulMemDep h ih
  have h := key m.support
  rw [Finsupp.degree_apply, Nat.cast_sum]
  exact h

theorem mvPolynomialEqSupport_2 (K : Type) [CommRing K] (Q : MvPolynomial ι (MvPolynomial ι K)) :
    mvPolynomialInProof_160 K Q = ∑ m ∈ Q.support, mvPolynomialInProof_201 K (Q.coeff m) * modularFormInProof_6 K m := by
  rw [mvPolynomialInProof_160, coe_eval₂Hom, eval₂_eq]
  rfl

variable [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)

omit [Fintype ι] [DecidableEq ι] in
theorem aevalIdentity_779 {R : Type} [CommRing R] [CharP R p] (x : ι → R)
    (G : MvPolynomial ι ℤ) : aeval x G ^ p = aeval (fun l => x l ^ p) G := by
  induction G using MvPolynomial.induction_on with
  | C n =>
    rw [← frobenius_def]
    simp only [eq_intCast, map_intCast]
  | add f g hf hg => rw [map_add, map_add, add_pow_char, hf, hg]
  | mul_X f l hf => rw [map_mul, map_mul, mul_pow, hf, aeval_X, aeval_X]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mvPolynomialEqAeval_55 (K : Type) [CommRing K] (G : MvPolynomial ι ℤ) :
    mvPolynomialInProof_201 K (map (Int.castRingHom K) G) = aeval (fun l => X (elimInr_2 l)) G := by
  rw [mvPolynomialInProof_201, ← algebraMap_int_eq, aeval_map_algebraMap]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem aevalIdentityEqBottom (K : Type) [CommRing K] (l : ι) :
    (aevalIdentity p (fun _ : ι => 2) K l).coeff 0 = X (elimInr_2 l) := by
  simp [aevalIdentity, elimInr_2]

omit [Fintype ι] in
theorem subfieldEqMvPolynomial :
    V.subfieldInProof_11 p = mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) V.Δ) ^ p := by
  have hpowImpl := aevalIdentity_779 p (R := idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
    (fun l => X (elimInr_2 l)) V.Δ
  rw [mvPolynomialEqAeval_55]
  refine Eq.trans ?_ hpowImpl.symm
  rw [DependentEqnMvPolynomialDependent.subfieldInProof_11, grpOver, ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [aevalIdentityEqBottom, Nat.add_one_sub_one, pow_one]
  rfl

omit [Fintype ι] in
theorem coeffEqMvPolynomial_3 (i : V.dependent) :
    (V.evalEqZero_4 p i).coeff 0 =
      mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) (V.eqn i)) := by
  rw [mvPolynomialEqAeval_55, DependentEqnMvPolynomialDependent.evalEqZero_4, ← WittVector.constantCoeff_apply, map_aeval,
    coe_eval₂Hom, aeval_def]
  congr 1
  exact RingHom.ext_int _ _

def mvPolynomialInProof_859 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0)
    (WittVector.wittAdd p 1)

theorem mvPolynomialNeZero_7 (τ : Type) : (p : MvPolynomial τ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial τ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective τ ℤ)).mpr
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem mvPolynomialIdentity_565 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem mvPolynomialIdentity_599 :
    (p : MvPolynomial (Fin 2) ℤ) * mvPolynomialInProof_859 p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg
    (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (mvPolynomialIdentity_565 p)
  simpa [mvPolynomialInProof_859] using h

theorem wittVectorEqMvPolynomial_2 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (mvPolynomialInProof_859 p) := by
  apply mul_left_cancel₀ (mvPolynomialNeZero_7 p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (mvPolynomialIdentity_599 p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [mvPolynomialIdentity_565]
  linear_combination -h1

theorem mvPolynomialIdentity_433 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) *
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, rename_X,
    map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem wittVectorEqMvPolynomial :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (mvPolynomialNeZero_7 p _) (mvPolynomialIdentity_433 p)

theorem coeffIdentity_13 {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (mvPolynomialInProof_859 p) := by
  rw [WittVector.add_coeff, wittVectorEqMvPolynomial_2]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) =
      ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem powerSeriesIdentity_3 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, wittVectorEqMvPolynomial]
  simp [WittVector.peval, Function.uncurry]

theorem mvPolynomialLeP : (mvPolynomialInProof_859 p).totalDegree ≤ p := by
  by_cases h0 : mvPolynomialInProof_859 p = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le _
  have h := mvPolynomialIdentity_599 p
  have hC : (p : MvPolynomial (Fin 2) ℤ) = C (p : ℤ) := by simp
  rw [hC] at h
  have e : (C (p : ℤ) * mvPolynomialInProof_859 p).totalDegree = (mvPolynomialInProof_859 p).totalDegree := by
    rw [totalDegree_mul_of_isDomain (by
      rw [Ne, C_eq_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero) h0, totalDegree_C,
      zero_add]
  rw [← e, h]
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]; simp)
  · refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_add (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)
    rw [totalDegree_X, totalDegree_X] at this
    simpa using Nat.mul_le_mul_left p this

omit [Fintype ι] [DecidableEq ι] in
theorem evalLeTotalDegree_2 {σ K : Type} [CommRing K] (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι K) (D : ℕ) (hvImpl : ∀ s, (v s).totalDegree ≤ D) :
    (eval₂Hom (Int.castRingHom _) v q).totalDegree ≤ q.totalDegree * D := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [coe_eval₂Hom, eval₂_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Int.castRingHom (MvPolynomial ι K)) (q.coeff m)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial ι K), totalDegree_C]
  rw [h1, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ s ∈ m.support, (v s ^ m s).totalDegree ≤ ∑ s ∈ m.support, m s * D :=
        Finset.sum_le_sum fun s _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hvImpl s))
    _ = m.degree * D := by rw [← Finset.sum_mul]; rfl
    _ ≤ q.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

omit [Fintype ι] [DecidableEq ι] in
theorem aevalEqEval_65 {R : Type} [CommRing R] [Algebra (ResidueGeometry.PrimeFieldClosure p) R]
    (g : ι → R) (f : MvPolynomial ι ℤ) :
    aeval g (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) f) = eval₂Hom (Int.castRingHom R) g f := by
  rw [aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

omit [Fintype ι] [DecidableEq ι] in
theorem grpOverEqMvPolynomial_2 (f : MvPolynomial ι ℤ) :
    grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) f) =
      mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) f) ^ p := by
  have hu : ∀ l : ι, (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) l).coeff 0 ^ p ^ (2 - 1) =
      (X (elimInr_2 l) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) ^ p := by
    intro l
    simp [aevalIdentity, WittVector.coeff_mk, elimInr_2]
  have hf : ∀ y : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
      y ^ p = frobenius (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) p y := fun y =>
    (frobenius_def _ _).symm
  rw [grpOver, mvPolynomialInProof_201, aevalEqEval_65, aevalEqEval_65, hf, coe_eval₂Hom,
    coe_eval₂Hom, hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · funext l; rw [hu l]; exact hf _

def AevalAevalIdentityCondition (D : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)) G).coeff 0 =
      mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) G) ∧
    (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) G).totalDegree ≤ D ∧
    ∃ h : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p), h.totalDegree ≤ p * D ∧
      (aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)) G).coeff 1 =
        ∑ j : ι, grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (map (Int.castRingHom _) (pderiv j G)) *
          X (elimInr_22 j) + mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) h

omit [DecidableEq ι] in
theorem AevalAevalIdentityCondition.mono {D D' : ℕ} {G : MvPolynomial ι ℤ} (hG : AevalAevalIdentityCondition p D G)
    (h : D ≤ D') : AevalAevalIdentityCondition p D' G := by
  obtain ⟨h0, hd, q, hq, h1⟩ := hG
  exact ⟨h0, hd.trans h, q, hq.trans (Nat.mul_le_mul_left _ h), h1⟩

omit [DecidableEq ι] in
theorem mvPolynomialInProof_940 (c : ℤ) : AevalAevalIdentityCondition p 0 (C c : MvPolynomial ι ℤ) := by
  have e : (aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)) (C c : MvPolynomial ι ℤ)) =
      WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)))
        (c : WittVector p (ResidueGeometry.PrimeFieldClosure p)) := by
    rw [aeval_C, map_intCast]; rfl
  refine ⟨?_, ?_, C ((c : WittVector p (ResidueGeometry.PrimeFieldClosure p)).coeff 1), ?_, ?_⟩
  · rw [e, WittVector.map_coeff, map_C, mvPolynomialInProof_201, aeval_C]
    congr 1
    rw [← WittVector.constantCoeff_apply, map_intCast]
    simp
  · rw [map_C, totalDegree_C]
  · rw [totalDegree_C]; exact Nat.zero_le _
  · rw [e, WittVector.map_coeff, mvPolynomialInProof_201, aeval_C]
    simp

omit [DecidableEq ι] in
theorem aevalIdentityWittVector_3 (l : ι) : AevalAevalIdentityCondition p 1 (X l) := by
  refine ⟨?_, ?_, 0, by simp, ?_⟩
  · simp [aevalIdentity, WittVector.coeff_mk, mvPolynomialInProof_201, elimInr_2]
  · rw [map_X]; exact (totalDegree_X _).le
  · rw [aeval_X, map_zero, add_zero, Finset.sum_eq_single l]
    · simp [aevalIdentity, WittVector.coeff_mk, elimInr_22]
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj)]
      simp
    · simp

omit [Fintype ι] [DecidableEq ι] in
theorem mvPolynomialEqEval_33 {σ : Type} (q : MvPolynomial σ ℤ)
    (v : σ → MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)) :
    mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (eval₂Hom (Int.castRingHom _) v q) =
      eval₂Hom (Int.castRingHom _) (fun s => mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) (v s)) q := by
  change (mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p)).toRingHom (eval₂ _ v q) = eval₂ _ _ q
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

omit [DecidableEq ι] in
theorem AevalAevalIdentityCondition.add {D : ℕ} {G H : MvPolynomial ι ℤ} (hG : AevalAevalIdentityCondition p D G)
    (hH : AevalAevalIdentityCondition p D H) : AevalAevalIdentityCondition p D (G + H) := by
  obtain ⟨hG0Impl, differentiableAtInProof_33, hPowIdentity_151, hQBound_3, hG1Impl⟩ := hG
  obtain ⟨hH0, differentiableOnBall_4, hSpectrum, hMvPolynomialDivisibility, expInProof_149⟩ := hH
  have hvImpl : (fun s => mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p)
      (![map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) G, map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) H] s)) =
      ![(aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)) G).coeff 0,
        (aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)) H).coeff 0] := by
    funext s; fin_cases s
    · exact hG0Impl.symm
    · exact hH0.symm
  refine ⟨?_, ?_, hPowIdentity_151 + hSpectrum + eval₂Hom (Int.castRingHom _)
    ![map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) G, map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) H]
    (mvPolynomialInProof_859 p), ?_, ?_⟩
  · rw [map_add, WittVector.add_coeff_zero, hG0Impl, hH0, map_add, map_add]
  · rw [map_add]; exact (totalDegree_add _ _).trans (max_le differentiableAtInProof_33 differentiableOnBall_4)
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le hQBound_3 hMvPolynomialDivisibility)) ?_)
    refine (evalLeTotalDegree_2 _ _ D ?_).trans
      (Nat.mul_le_mul_right _ (mvPolynomialLeP p))
    intro s; fin_cases s
    · exact differentiableAtInProof_33
    · exact differentiableOnBall_4
  · rw [map_add, coeffIdentity_13, hG1Impl, expInProof_149, map_add, map_add, mvPolynomialEqEval_33, hvImpl]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring

omit [DecidableEq ι] in
theorem AevalAevalIdentityCondition.mul {D E : ℕ} {G H : MvPolynomial ι ℤ} (hG : AevalAevalIdentityCondition p D G)
    (hH : AevalAevalIdentityCondition p E H) : AevalAevalIdentityCondition p (D + E) (G * H) := by
  obtain ⟨hG0Impl, differentiableAtInProof_33, hPowIdentity_151, hQBound_3, hG1Impl⟩ := hG
  obtain ⟨hH0, differentiableOnBall_4, hSpectrum, hMvPolynomialDivisibility, expInProof_149⟩ := hH
  refine ⟨?_, ?_, map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) G ^ p * hSpectrum +
    map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) H ^ p * hPowIdentity_151, ?_, ?_⟩
  · rw [map_mul, WittVector.mul_coeff_zero, hG0Impl, hH0, map_mul, map_mul]
  · rw [map_mul]; exact (totalDegree_mul _ _).trans (Nat.add_le_add differentiableAtInProof_33 differentiableOnBall_4)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) G) p).trans
        (Nat.mul_le_mul_left p differentiableAtInProof_33)
      nlinarith
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pow (map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) H) p).trans
        (Nat.mul_le_mul_left p differentiableOnBall_4)
      nlinarith
  · rw [map_mul, powerSeriesIdentity_3, hG0Impl, hH0, hG1Impl, expInProof_149, ← grpOverEqMvPolynomial_2,
      ← grpOverEqMvPolynomial_2]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, grpOverEqMvPolynomial_2]
    simp only [Finset.mul_sum, mul_add]
    simp only [mul_assoc, map_pow]
    ring

omit [DecidableEq ι] in
theorem mvPolynomialInProof_718 (l : ι) (e : ℕ) :
    AevalAevalIdentityCondition p e ((X l : MvPolynomial ι ℤ) ^ e) := by
  induction e with
  | zero => rw [pow_zero, ← C_1]; exact mvPolynomialInProof_940 p 1
  | succ e ih => rw [pow_succ]; exact ih.mul p (aevalIdentityWittVector_3 p l)

omit [DecidableEq ι] in
theorem degreeMonomial_3 (m : ι →₀ ℕ) (c : ℤ) :
    AevalAevalIdentityCondition p m.degree (monomial m c) := by
  classical
  rw [monomial_eq, Finsupp.prod]
  have hprodImpl : ∀ s : Finset ι, AevalAevalIdentityCondition p (∑ l ∈ s, m l)
      (∏ l ∈ s, (X l : MvPolynomial ι ℤ) ^ m l) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, ← C_1]; exact mvPolynomialInProof_940 p 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (mvPolynomialInProof_718 p a (m a)).mul p ih
  have := (mvPolynomialInProof_940 p c).mul p (hprodImpl m.support)
  rw [zero_add] at this
  exact this

omit [DecidableEq ι] in
theorem totalDegreeInProof_6 (G : MvPolynomial ι ℤ) :
    AevalAevalIdentityCondition p G.totalDegree G := by
  classical
  conv => enter [3]; rw [G.as_sum]
  have h0 := (mvPolynomialInProof_940 (ι := ι) p 0).mono p (Nat.zero_le G.totalDegree)
  rw [C_0] at h0
  exact Finset.sum_induction _ (AevalAevalIdentityCondition p G.totalDegree) (fun _ _ ha hb => ha.add p hb) h0
    fun m hm => (degreeMonomial_3 p m _).mono p (le_totalDegree hm)

theorem totalDegreeEqGrpOver (i : V.dependent) :
    ∃ h : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p), h.totalDegree ≤ p * (V.eqn i).totalDegree ∧
      (V.evalEqZero_4 p i).coeff 1 = ∑ j, grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)
        (map (Int.castRingHom _) (pderiv j (V.eqn i))) * X (elimInr_22 j) +
        mvPolynomialInProof_201 (ResidueGeometry.PrimeFieldClosure p) h := by
  obtain ⟨-, -, h, hh, he⟩ := totalDegreeInProof_6 p (V.eqn i)
  exact ⟨h, hh, he⟩

end DependentFrobeniusDefTheory

end Arithmetic.AbelianHeights
