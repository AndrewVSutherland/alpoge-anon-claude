import P.AbcPolynomialMethod.GrowthSteps.IsAdmissible

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.EffectiveForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
private theorem addIdentity_99 (ω : ι → ℝ) (a b : ProjectiveVarietiesCondition dep) : asIdealEqP p ω (a + b) = asIdealEqP p ω a + asIdealEqP p ω b
    := by
  simp [asIdealEqP, map_add]

private theorem qMemDep_3 {ω : ι → ℝ} {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω x) (h : x
    ≤ y) :
    Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun b hb => (depIffSupport.1 hQ b hb).trans h

private theorem mulMemDep_12 {ω : ι → ℝ} {x y : ℝ} {P Q : idealMvPowerSeries K dep} (hP : P ∈ submoduleDep p dep K ω x)
    (hQ : Q ∈ submoduleDep p dep K ω y) : P * Q ∈ submoduleDep p dep K ω (x + y) := by
  classical
  rw [depIffSupport] at hP hQ ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul P Q ha)
  rw [addIdentity_99]
  exact add_le_add (hP b hb) (hQ c hc)

private theorem depMembership_2 (ω : ι → ℝ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  rw [depIffSupport]
  intro a ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [asIdealEqP]

private theorem powMemDep_6 {ω : ι → ℝ} {x : ℝ} {P : idealMvPowerSeries K dep} (hP : P ∈ submoduleDep p dep K ω x) (k :
    ℕ) :
    P ^ k ∈ submoduleDep p dep K ω (k * x) := by
  induction k with
  | zero => simpa using depMembership_2 ω
  | succ k ih =>
    rw [pow_succ]
    have h := mulMemDep_12 ih hP
    rwa [show (k : ℝ) * x + x = ((k + 1 : ℕ) : ℝ) * x by push_cast; ring] at h

private theorem depMembership_21 (ω : ι → ℝ) (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω (ω v.1.1 *
    natDegreeBound p v) := by
  rw [depIffSupport]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index]

omit [Fact p.Prime] in
private theorem unfoldFinsuppLe_2 (a : ProjectiveVarietiesCondition dep) : 0 ≤ asIdealEqP p (1 : ι → ℝ) a := by
  unfold asIdealEqP
  rw [Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ =>
    nsmul_nonneg (by simp only [Pi.one_apply, one_mul, natDegreeBound]; positivity) _

end Degrees

section Growth
variable {a : ℕ} {G : ℕ → ℕ}

private theorem powBoundInProof_177 (hG : MonotoneCondition a G) (x : ℕ) : (x + 2) ^ 2 ≤ G x := by
  calc (x + 2) ^ 2 ≤ (a + x + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = arithmeticInProof a x := rfl
    _ ≤ G x := hG.2 x

private theorem addBound_247 (hG : MonotoneCondition a G) {u v z : ℕ} (hu : u ≤ z) (hvImpl : v ≤ z) : u + v + u *
    v ≤ G z := by
  have := powBoundInProof_177 hG z
  nlinarith [Nat.mul_le_mul hu hvImpl]

private theorem powBoundInProof_6 (hG : MonotoneCondition a G) {i j x y : ℕ} (hij : i ≤ j) (hxy : x ≤ y) :
    G^[i] x ≤ G^[j] y := by
  have hstepImpl : ∀ k z, G^[k] z ≤ G^[k + 1] z := fun k z => by
    rw [Function.iterate_succ_apply']
    have := powBoundInProof_177 hG (G^[k] z)
    nlinarith
  calc G^[i] x ≤ G^[i] y := (hG.1.iterate i) hxy
    _ ≤ G^[j] y := by
      induction hij with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hstepImpl _ _)

private theorem powBoundInProof_386 (hG : MonotoneCondition a G) {i x y : ℕ} (h : x ≤ G^[i] y) : G x ≤ G^[i + 1] y
    := by
  rw [Function.iterate_succ_apply']
  exact hG.1 h

end Growth

section Points
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ}

private theorem wittVectorGt {I : Ideal (MvPolynomial γ ℤ)} {c : γ → WittVector p (PrimeFieldClosure p)} (hc :
    AevalCondition_3 I c)
    (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] :
    AevalCondition_3 I fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) := by
  intro f hf
  have h := congrArg (WittVector.map (algebraMap (PrimeFieldClosure p) S)) (hc f hf)
  rw [map_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

end Points

section sectionsInProof_3
variable {a : ℕ} {G : ℕ → ℕ}

private theorem powBoundInProof_396 (hG : MonotoneCondition a G) (x : ℕ) : (a + x + 2) ^ 4 ≤ G x := by
  calc (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤
          a + 10) 2))
    _ = arithmeticInProof a x := rfl
    _ ≤ G x := hG.2 x

private theorem xLePow_4 (hG : MonotoneCondition a G) {u i j x : ℕ} (h : u ≤ G^[i] x) (hij : i ≤ j) : u
    ≤ G^[j] x :=
  h.trans (powBoundInProof_6 hG hij le_rfl)

private theorem addLeMax (hG : MonotoneCondition a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hvImpl : v ≤ G^[i] x) :
    u + v ≤ G^[i + 1] x := by
  have := addBound_247 hG hu hvImpl
  rw [Function.iterate_succ_apply']
  omega

private theorem mulLeMax_2 (hG : MonotoneCondition a G) {u v i x : ℕ} (hu : u ≤ G^[i] x) (hvImpl : v ≤ G^[i] x) :
    u * v ≤ G^[i + 1] x := by
  have := addBound_247 hG hu hvImpl
  rw [Function.iterate_succ_apply']
  omega

private theorem xLePow_23 (hG : MonotoneCondition a G) (i x : ℕ) : x ≤ G^[i] x :=
  powBoundInProof_6 hG (Nat.zero_le i) le_rfl

end sectionsInProof_3

section ForAllDataFrameCondition_3
variable {γ Φ : Type} {s : ℕ}

private theorem boundedDegree_53 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g') (hP :
    Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem boundedDegree_57 {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)} {g g' : ℕ} (h :
    g ≤ g')
    (hq : NatDegreeBoundedDegreeCondition g q) : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => boundedDegree_53 h (hq.2 k)⟩

private theorem isAdmissibleInProof_4 [Fintype γ] [Fintype Φ] {𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit} {I : Ideal
    (MvPolynomial
    γ ℤ)} {g g' : ℕ}
    (hV : IsAdmissibleImpl g 𝓜 I) (h : g ≤ g') : IsAdmissibleImpl g' 𝓜 I :=
  ⟨hV.1, hV.2.1, hV.2.2.1.trans h, boundedDegree_53 h hV.2.2.2.1, boundedDegree_57 h hV.2.2.2.2.1,
    fun f => boundedDegree_57 h (hV.2.2.2.2.2.1 f), fun β => boundedDegree_53 h (hV.2.2.2.2.2.2
        β)⟩

private theorem evalLeTotalDegree {σ τ R : Type} [CommRing R] (F : MvPolynomial σ ℤ)
    (x : σ → MvPolynomial τ R) (hx : ∀ i, (x i).totalDegree ≤ 1) :
    (eval₂ (Int.castRingHom _) x F).totalDegree ≤ F.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  have h0 : ((Int.castRingHom (MvPolynomial τ R)) (F.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial τ R), totalDegree_C]
  calc _ ≤ 0 + ∑ i ∈ d.support, (x i ^ d i).totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add h0.le (totalDegree_finsetProd _ _))
    _ ≤ ∑ i ∈ d.support, d i := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (by nlinarith [hx i])
    _ ≤ F.totalDegree := le_totalDegree hd

end ForAllDataFrameCondition_3

section Sections
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s
    Φ Unit}
  {I : Ideal (MvPolynomial γ ℤ)} {𝒞 : WittVectorData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (PrimeFieldClosure p)}

private def elimInrDep_8 {ι : Type} (hn : 0 < n) (l : ι) : elimInr fun _ : ι => n := ⟨(l, 0), hn⟩

private theorem subfieldMembership_3 {ι : Type} (hn : 0 < n) (l : ι) :
    (X (elimInrDep_8 hn l) : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n ι) ∈ submoduleDep p
        (fun _ : ι => n) (PrimeFieldClosure p) 1 (1 / (p : ℝ) ^ (n - 1))
        := by
  have h := depMembership_21 (p := p) (K := PrimeFieldClosure p) (1 : ι → ℝ) (elimInrDep_8 (n := n) hn l)
  convert h using 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [Pi.one_apply, one_mul, natDegreeBound, elimInrDep_8, zero_add, pow_one, Nat.add_sub_cancel]
  congr 1
  rw [one_div, ← inv_pow, eq_div_iff (pow_ne_zero _ hp), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hp), one_mul]

private theorem coeffIdentity_4 {S : Type} [CommRing S] (x : WittVector p S) (k : ℕ) :
    (x ^ k).coeff 0 = x.coeff 0 ^ k := map_pow WittVector.constantCoeff x k

private theorem arithmeticInProof_152 {b D k k' : ℕ} {P : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n Φ} (hP :
    WittVectorMvPolynomialCondition 𝓜 𝒞 p n c b D
    k P)
    (hk : k ≤ k') : WittVectorMvPolynomialCondition 𝓜 𝒞 p n c b D k' P := fun f =>
  let ⟨R, hR, hvImpl⟩ := hP f
  ⟨R, qMemDep_3 hR (by exact_mod_cast hk), hvImpl⟩

private theorem powIdentity_157 {S : Type} [CommRing S] (A E Y W x₁ x₂ : S) (D r q i N : ℕ) (hN : r *
    q = i + N)
    (hYW : Y * W = 1) : (A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i =
      (A * Y ^ (D + r)) ^ q * (E * ((x₁ * W - x₂ * W) ^ i * W ^ N)) := by
  have key : Y ^ (r * q) * W ^ i * W ^ N = 1 := by
    rw [mul_assoc, ← pow_add, ← hN, ← mul_pow, hYW, one_pow]
  have e1 : (A * Y ^ (D + r)) ^ q = (A * Y ^ D) ^ q * Y ^ (r * q) := by
    rw [pow_add, ← mul_assoc, mul_pow (A * Y ^ D), ← pow_mul]
  have e2 : (x₁ * W - x₂ * W) ^ i = (x₁ - x₂) ^ i * W ^ i := by rw [← sub_mul, mul_pow]
  rw [e1, e2]
  linear_combination (-((A * Y ^ D) ^ q * E * (x₁ - x₂) ^ i)) * key

private theorem oneLePowOut_2 (hn : 0 < n) (hH : AevalConditionIsUnitCondition_3 𝓜 I) (hc :
    AevalCondition_3 I c) {b D
    k : ℕ}
    {P : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n Φ} (hP : WittVectorMvPolynomialCondition 𝓜 𝒞 p n c b D k P) (a₁ a₂ : Φ) {i r : ℕ}
        (hir : i ≤ r) :
    WittVectorMvPolynomialCondition 𝓜 𝒞 p n c b (D + r) (k + r) (P * (X (elimInrDep_8 hn a₁) - X (elimInrDep_8 hn a₂)) ^ i)
        := by
  intro f
  obtain ⟨R, hR, hValueEqZero_16⟩ := hP f
  have hq1Impl : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hPowEqLeMulOfPosRight : i ≤ r * p ^ (n - 1) := hir.trans (Nat.le_mul_of_pos_right r hq1Impl)
  let Z : Option Φ → SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (ζ ⊕ Option Φ) :=
      fun o => X (elimInrDep_8 hn (Sum.inr o))
  refine ⟨R * ((Z (some a₁) - Z (some a₂)) ^ i * Z none ^ (r * p ^ (n - 1) - i)), ?_, ?_⟩
  · have hw := fun o => subfieldMembership_3 (p := p) hn (Sum.inr o : ζ ⊕ Option Φ)
    have h := mulMemDep_12 hR (mulMemDep_12 (powMemDep_6 (Submodule.sub_mem _ (hw (some
        a₁)) (hw (some a₂))) i)
      (powMemDep_6 (hw none) (r * p ^ (n - 1) - i)))
    refine qMemDep_3 h (le_of_eq ?_)
    have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out :
        p.Prime).ne_zero)
    rw [Nat.cast_sub hPowEqLeMulOfPosRight]
    push_cast
    field_simp
    ring
  · intro S _ _ T Θ v u hptImpl
    have hinv := (hH _ _ T Θ v (wittVectorGt hc S) hptImpl.1 hptImpl.2.1 hptImpl.2.2).2.1 f.2
    have hYW : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
    obtain ⟨N, hN⟩ : ∃ N, r * p ^ (n - 1) = i + N := ⟨_, (Nat.add_sub_cancel' hPowEqLeMulOfPosRight).symm⟩
    rw [map_mul, map_pow, map_sub, hValueEqZero_16 S T Θ v u hptImpl, hN, Nat.add_sub_cancel_left]
    simp only [mvPolynomialIteratedPreimage, WittVectorData.mvPolynomialInProof_81, WittVectorData.elimEvalIdentity, WittVector.mul_coeff_zero,
        coeffIdentity_4, Z,
      map_mul, map_pow, map_sub, depEqCoeff]
    simp only [elimInrDep_8, Sum.elim_inr, Option.elim_some, Option.elim_none,
        WittVector.mul_coeff_zero, one_mul]
    exact powIdentity_157 _ _ _ _ _ _ _ _ _ _ _ hN hYW

end Sections

section Discriminant
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} {n : ℕ}

private def mvPolynomialSubfield_7 (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) (c : γ → WittVector p (PrimeFieldClosure p)) (q : ℕ) :
    MvPolynomial (Fin
    s) (PrimeFieldClosure p) :=
  eval₂ (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ q)) X) 𝓜.dl

private theorem totalDegreeBound_16 (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) (c : γ → WittVector p (PrimeFieldClosure
    p)) (q : ℕ) :
    (mvPolynomialSubfield_7 𝓜 c q).totalDegree ≤ 𝓜.dl.totalDegree :=
  evalLeTotalDegree _ _ fun i => by
    cases i with
    | inl g => simp only [Sum.elim_inl, totalDegree_C, zero_le_one]
    | inr l => simp only [Sum.elim_inr, totalDegree_X, le_refl]

private theorem subfieldEqAeval (hn : 0 < n) {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : Pt p (Fin s)
    S)
    (h : MvPolynomial (Fin s) (PrimeFieldClosure p)) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) T (grpOver p (fun _ : Fin s => n) (PrimeFieldClosure p) h) =
      aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) h := by
  have : (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T).comp (grpOver p (fun _ : Fin s => n) (PrimeFieldClosure p)) =
      aeval fun l => (T l).coeff 0 ^ p ^ (n - 1) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X, map_pow]
    congr 1
    have hu : (aevalIdentity p (fun _ : Fin s => n) (PrimeFieldClosure p) l).coeff 0 = X (elimInrDep_8 hn l) := by
      simp [aevalIdentity, hn, elimInrDep_8]
    rw [hu, depEqCoeff]
    rfl
  exact DFunLike.congr_fun this h

private theorem subfieldEqDerivation_2 (hn : 0 < n) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ Unit) (c : γ → WittVector
    p (PrimeFieldClosure p)) {S
    : Type}
    [CommRing S] [Algebra (PrimeFieldClosure p) S] [CharP S p] (T : Pt p (Fin s) S) :
    ev (PrimeFieldClosure p) (fun _ : Fin s => n) T (grpOver p (fun _ : Fin s => n) (PrimeFieldClosure p) (mvPolynomialSubfield_7 𝓜 c (p ^ (n - 1))))
        =
      (mvPolynomialInProof_13
          (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^ p ^ (n - 1)
          := by
  have : ExpChar S p := ExpChar.prime (Fact.out : p.Prime)
  rw [subfieldEqAeval hn, mvPolynomialSubfield_7]
  have key : (aeval (fun l => (T l).coeff 0 ^ p ^ (n - 1)) : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p]
      S).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C ((c g).coeff 0 ^ p ^ (n - 1))) X)) =
      (iterateFrobenius S p (n - 1)).comp (WittVector.constantCoeff.comp
        (mvPolynomialInProof_13 (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T)) := by
    refine ringHom_ext (fun r => by simp) fun l => ?_
    cases l with
    | inl g => simp [mvPolynomialInProof_13, iterateFrobenius_def, WittVector.map_coeff]
    | inr l => simp [mvPolynomialInProof_13, iterateFrobenius_def]
  have := DFunLike.congr_fun key 𝓜.dl
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def] at this
  exact this

end Discriminant

section MvPowerSeriesCondition
variable {p : ℕ} [Fact p.Prime] {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ} {𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s
    Φ Unit}
  {𝒞 : WittVectorData Φ η ψ ζ} {n : ℕ} {c : γ → WittVector p (PrimeFieldClosure p)}

omit [Fact p.Prime] in
private theorem hasAntidiagonalMemAntidiagonalLe {J : ProjectiveVarietiesCondition fun _ : Fin s => n}
    {q : (ProjectiveVarietiesCondition fun _ : Fin s => n) × (ProjectiveVarietiesCondition fun _ : Fin s => n)} (hq : q ∈
        Finset.HasAntidiagonal.antidiagonal J) : asIdealEqP p 1 q.1 ≤ asIdealEqP p 1 J ∧ asIdealEqP p 1 q.2 ≤ asIdealEqP p 1 J
        := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [← hq, addIdentity_99]
  exact ⟨le_add_of_nonneg_right (unfoldFinsuppLe_2 _), le_add_of_nonneg_left (unfoldFinsuppLe_2 _)⟩

private theorem mvPolynomialEquivFin {Y : Type} [Fintype Y] {b D e : ℕ} (A : Y →
    SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n (Fin
    s))
    (P : Y → SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n Φ) (h : MvPolynomial (Fin s) (PrimeFieldClosure p)) (h0 : h ≠ 0) (hdegImpl
        : h.totalDegree ≤
        e)
    (hA : ∀ y, A y ∈ submoduleDep p _ _ 1 e) (hP : ∀ y, WittVectorMvPolynomialCondition 𝓜 𝒞 p n c b D e (P y))
    (hvalImpl : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] T Θ (v : Pt p Φ S), IsPointWittVectorCondition 𝓜 p c T Θ v
        →
      ev (PrimeFieldClosure p) _ T (grpOver p (fun _ : Fin s => n) _ h) = ∑ y, ev (PrimeFieldClosure p) _ T (A y) * ev (PrimeFieldClosure p) _ v (P
          y)) :
    MvPolynomialTotalDegreeCondition_25 𝓜 𝒞 p n c b D e := by
  let mvPolynomialInProof_12 := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun i => A (mvPolynomialInProof_12.symm i), fun i => P (mvPolynomialInProof_12.symm i), h, h0, hdegImpl,
    fun i => ⟨hA _, hP _⟩, ?_⟩
  intro S _ _ T Θ v hptImpl
  rw [hvalImpl S T Θ v hptImpl]
  exact (Equiv.sum_comp mvPolynomialInProof_12.symm fun y => ev (PrimeFieldClosure p) _ T (A y) * ev (PrimeFieldClosure p) _ v (P y)).symm

end MvPowerSeriesCondition

theorem hDPowBound : WittVectorCondition_6 := by
  intro hOne a G G' stepsInProof hJC hJEqVolume hST numInProof_6 γ Φ η ψ ζ _ _ _ _ s 𝓜 I 𝒞 n g hV hn hns
  have hG := stepsInProof.1
  obtain ⟨hH, ⟨a₁, a₂, f₁, f₂, hΘ⟩, hB⟩ := id hV
  obtain ⟨D', hD', wittVector_119⟩ := hST γ Φ s 𝓜 I n (2 * (s + 1) * n) g hV hn
  have hgt : g + n + 2 * (s + 1) * n ≤ G g := by
    have h4 := powBoundInProof_396 hG g
    have h1 : n ≤ a + g + 2 := by omega
    have h2 : s + 1 ≤ a + g + 2 := by omega
    have h3 : g ≤ a + g + 2 := by omega
    have h5 : 2 ≤ a + g + 2 := by omega
    have h6Impl : 2 * (s + 1) * n ≤ 2 * ((a + g + 2) * (a + g + 2)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 h1)
    have h7 : 2 * (a + g + 2) ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul_right _ h5
    have h8Impl : 4 * ((a + g + 2) * (a + g + 2)) ≤ (a + g + 2) ^ 4 := by
      rw [show (a + g + 2) ^ 4 = ((a + g + 2) * (a + g + 2)) * ((a + g + 2) * (a + g + 2)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 h5)
    omega
  have hPowEqHD : D' ≤ G^[2] g := hD'.trans (hG.1 hgt)
  have hg2 : 2 * g + g ≤ G^[2] g := by
    have := powBoundInProof_177 hG g
    have := xLePow_4 hG (i := 1) (j := 2) (x := g) (u := G g) le_rfl (by norm_num)
    nlinarith
  refine ⟨2 * g + D' + g, ?_, ?_⟩
  · have h := addLeMax hG hg2 hPowEqHD
    have h9Impl := xLePow_4 hG h (by norm_num : 2 + 1 ≤ 9)
    have := stepsInProof.2 g
    omega
  intro b p _ hp c hc hBallMembership_3
  have hx0 : g ≤ G^[0] (g + b) := by simp
  have hb0Impl : b ≤ G^[0] (g + b) := by simp
  have hg₁ : b * g + 2 * g ≤ G^[1] (g + b) := by
    have := addBound_247 hG (le_refl (g + b)) (le_refl (g + b))
    simp only [Function.iterate_one]
    nlinarith
  have hPowEqIterateSuccApply : G (b * g + 2 * g) ≤ G^[2] (g + b) := powBoundInProof_386 hG hg₁
  have hPowEqPowBound_5 : D' ≤ G^[2] (g + b) := hPowEqHD.trans (powBoundInProof_6 hG le_rfl (by omega))
  have hg₂ : G (b * g + 2 * g) + D' ≤ G^[3] (g + b) := addLeMax hG hPowEqIterateSuccApply hPowEqPowBound_5
  have hgx : ∀ i, g ≤ G^[i] (g + b) := fun i => (by omega : g ≤ g + b).trans (xLePow_23 hG i
      _)
  have hfin : ∀ u, u ≤ G^[9] (g + b) → u ≤ G' (g + b) := fun u hu => hu.trans (stepsInProof.2 _)
  obtain ⟨P, hPdeg, hPdegInProof_2, hCoord⟩ := hOne γ Φ η ψ ζ s 𝓜 I 𝒞 n g g b hV hn p c hc hBallMembership_3
  have hLeTransIdentity_15 : g ≤ b * g + 2 * g := by nlinarith
  obtain ⟨N, hTotalDegreeLeD, P', hNatDegreeIdentity_10, inlInr, wittVector_115⟩ :=
    hJEqVolume γ Φ s 𝓜 I n (b * g + 2 * g) (isAdmissibleInProof_4 hV hLeTransIdentity_15) hn (by omega) p c hc P hPdeg hPdegInProof_2
  obtain ⟨e₁, he₁, naturalInProof_54⟩ := numInProof_6 s n (G (b * g + 2 * g)) (by omega) hn
  have hPowEqPowBound_16 : e₁ ≤ G^[3] (g + b) := he₁.trans (powBoundInProof_386 hG hPowEqIterateSuccApply)
  have hpe : e₁ < p := (hfin _ (xLePow_4 hG hPowEqPowBound_16 (by norm_num))).trans_lt hp
  obtain ⟨m, J, A, h, listHeightLog, hTotalDegreeIdentity, hEqInProof_34, hJA⟩ := naturalInProof_54 p hpe (PrimeFieldClosure p) N inlInr hTotalDegreeLeD
  obtain ⟨Δ, hΔ⟩ := wittVector_119 p c hc
  have hAddEqBy_12 : g ≤ G (b * g + 2 * g) + D' := by
    have h1 : b * g + 2 * g ≤ G (b * g + 2 * g) := by
      have := powBoundInProof_177 hG (b * g + 2 * g); nlinarith
    omega
  obtain ⟨E, hE, hPBound_6⟩ := hJC γ Φ s 𝓜 I n (G (b * g + 2 * g) + D') (isAdmissibleInProof_4 hV hAddEqBy_12) hn (by
      omega)
  choose! B hAevalEqMulLeMulRight_2 hMvPolynomialEqIsomorphic using hPBound_6 p c hc
  have hEx : E ≤ G^[4] (g + b) := hE.trans (powBoundInProof_386 hG hg₂)
  have hTotalDegreeLeG : 𝓜.W.natDegree ≤ g := hB.2.2.1.1
  let XaImpl : SharpInequalityReduction.ExplicitBoundsCarrier_2 (PrimeFieldClosure p) n Φ := X (elimInrDep_8 hn a₁) - X (elimInrDep_8 hn a₂)
  by_cases hδ : mvPolynomialSubfield_7 𝓜 c (p ^ (n - 1)) = 0
  ·
    refine ⟨0, Fin.elim0, Fin.elim0, 1, one_ne_zero, by simp, fun i => i.elim0, ?_⟩
    intro S _ _ T Θ v hptImpl
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
    exfalso
    have hu : IsUnit ((mvPolynomialInProof_13
        (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff
        0 ^
        p ^ (n - 1)) := (hptImpl.1.map WittVector.constantCoeff).pow _
    rw [← subfieldEqDerivation_2 hn 𝓜 c T, hδ, map_zero, map_zero] at hu
    exact not_isUnit_zero hu
  refine mvPolynomialEquivFin (Y := Σ i : Fin m, {q // q ∈ Finset.HasAntidiagonal.antidiagonal (J
      i)} ×
      Fin 𝓜.W.natDegree) (fun y => A y.1 * B (Δ y.2.1.1.2 P') y.2.2) (fun y => Δ y.2.1.1.1 P * XaImpl
          ^ (y.2.2 : ℕ))
    (h * mvPolynomialSubfield_7 𝓜 c (p ^ (n - 1)) ^ E) (mul_ne_zero listHeightLog (pow_ne_zero _ hδ)) ?_ ?_ ?_ ?_
  ·
    refine (totalDegree_mul _ _).trans ((add_le_add hTotalDegreeIdentity ((totalDegree_pow _ _).trans
      (Nat.mul_le_mul_left _ ((totalDegreeBound_16 𝓜 c _).trans hB.2.1.1)))).trans (hfin _ ?_))
    have h5 := mulLeMax_2 hG hEx (hgx 4)
    have h6Impl := addLeMax hG (xLePow_4 hG hPowEqPowBound_16 (by norm_num : 3 ≤ 5)) h5
    exact xLePow_4 hG h6Impl (by norm_num)
  ·
    intro y
    have hq := hasAntidiagonalMemAntidiagonalLe (p := p) y.2.1.2
    have hmem := (hΔ _ (hq.2.trans (hJA y.1).1)).1 _ P' hNatDegreeIdentity_10
    refine qMemDep_3 (mulMemDep_12 (hJA y.1).2 (hAevalEqMulLeMulRight_2 _ hmem y.2.2)) ?_
    have h4 := powBoundInProof_386 hG hg₂
    have h5 := addLeMax hG (xLePow_4 hG hPowEqPowBound_16 (by norm_num : 3 ≤ 4)) h4
    exact_mod_cast hfin _ (xLePow_4 hG h5 (by norm_num))
  ·
    intro y
    have hq := hasAntidiagonalMemAntidiagonalLe (p := p) y.2.1.2
    have h1 := (hΔ _ (hq.1.trans (hJA y.1).1)).2.1 η ψ ζ 𝒞 b (2 * g) (b * g + 2 * g) P hCoord
    have h2 := oneLePowOut_2 hn hH hc h1 a₁ a₂ (i := y.2.2) (r := g) (y.2.2.2.le.trans hTotalDegreeLeG)
    refine arithmeticInProof_152 h2 (hfin _ ?_)
    have h3 := addLeMax hG (xLePow_4 hG hg₁ (by norm_num : 1 ≤ 2)) hPowEqPowBound_5
    have h4 := addLeMax hG h3 (hgx 3)
    exact xLePow_4 hG h4 (by norm_num)
  ·
    intro S _ _ T Θ v hptImpl
    rcases subsingleton_or_nontrivial S with hS | hS
    · exact Subsingleton.elim _ _
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) S).injective p
    have hCarrierBound : Θ.coeff 0 = ev (PrimeFieldClosure p) _ v XaImpl := by
      have hd := (hΘ (WittVector p S) _ T Θ v (wittVectorGt hc S) hptImpl.1 hptImpl.2.1 hptImpl.2.2).1
      rw [← hd, map_sub, depEqCoeff, depEqCoeff]
      change WittVector.constantCoeff (v a₁ - v a₂) =
        WittVector.constantCoeff (v a₁) - WittVector.constantCoeff (v a₂)
      exact map_sub _ _ _
    rw [map_mul, map_mul, map_pow, map_pow, subfieldEqDerivation_2 hn 𝓜 c T, hEqInProof_34, map_sum, Finset.sum_mul,
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, (hΔ (J i) (hJA i).1).2.2 N P P' wittVector_115 S T Θ v hptImpl, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal (J i)), Finset.mul_sum,
          Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hq := hasAntidiagonalMemAntidiagonalLe (p := p) q.2
    have hOneBound_30 := hMvPolynomialEqIsomorphic _ ((hΔ _ (hq.2.trans (hJA i).1)).1 _ P' hNatDegreeIdentity_10) S T Θ v hptImpl
    calc _ = ev (PrimeFieldClosure p) _ T (A i) * ev (PrimeFieldClosure p) _ v (Δ q.1.1 P) *
          ((mvPolynomialInProof_13
              (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^ (E * p
              ^ (n - 1)) *
            ev (PrimeFieldClosure p) _ v (Δ q.1.2 P')) := by
          rw [← pow_mul, Nat.mul_comm (p ^ (n - 1)) E]
          ring
      _ = _ := by
          rw [hOneBound_30, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, map_mul, map_pow, hCarrierBound]
          ring

end ExplicitBounds.NumberFieldAbc.GrowthSteps
