import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

namespace MemComplMemFinsetProdTheory

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem supportIdentity_5 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem qMemDep {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω x) (h : x ≤ y) : Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depMembership_2 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

theorem depBound_8 (x y : ℝ) : submoduleDep p dep K ω x * submoduleDep p dep K ω y ≤ submoduleDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mulMemDep ha hb

theorem xMemMul {M M' N N' : Submodule K (idealMvPowerSeries K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : idealMvPowerSeries K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem depBound {x y : ℝ} (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y := fun _ hQ => qMemDep hQ h

theorem mulMemDep_10 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ M * submoduleDep p dep K ω x) (hQ : Q ∈ submoduleDep p dep K ω y) : P * Q ∈ M * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * submoduleDep p dep K ω x * submoduleDep p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact xMemMul le_rfl (depBound_8 x y) h1

theorem mulMemDep_7 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ submoduleDep p dep K ω x) (hQ : Q ∈ M * submoduleDep p dep K ω y) : P * Q ∈ M * submoduleDep p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mulMemDep_10 M hQ hP

theorem mulMemDep_8 (A B : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ A * submoduleDep p dep K ω x) (hQ : Q ∈ B * submoduleDep p dep K ω y) : P * Q ∈ (A * B) * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * submoduleDep p dep K ω x * (B * submoduleDep p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact xMemMul le_rfl (depBound_8 x y) h1

theorem pMemDep (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P : idealMvPowerSeries K dep} (hP : P ∈ M * submoduleDep p dep K ω x) (h : x ≤ y) :
    P ∈ M * submoduleDep p dep K ω y :=
  xMemMul le_rfl (depBound h) hP

theorem pMemSubmoduleDep_5 (M : Submodule K (idealMvPowerSeries K dep)) {P : idealMvPowerSeries K dep} (hP : P ∈ M) : P ∈ M * submoduleDep p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (depMembership_2 (p := p) (ω := ω))

theorem prodMemDep {α : Type} (S : Finset α) (f : α → idealMvPowerSeries K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDep p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDep p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulMemDep (h j (Finset.mem_insert_self _ _)) (ih fun i mvPolynomialInProof_63 => h i (Finset.mem_insert_of_mem mvPolynomialInProof_63))

end gen

section aevalIdentity_36
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem depMembership_23 {α : Type} [DecidableEq α] (M : Submodule K (idealMvPowerSeries K dep)) (A : α → Submodule K (idealMvPowerSeries K dep))
    (y : α → idealMvPowerSeries K dep) {a b c e β : ℝ} (hAddBound_15 : e + a ≤ β) (hBBound_7 : b ≤ β) (hCBound_5 : c ≤ β)
    (hA : ∀ i, A i ≤ submoduleDep p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDep p dep K ω a ⊔ M * submoduleDep p dep K ω b) (hc : ∀ i, y i ∈ submoduleDep p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDep p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDep p dep K ω (S.card * a) ⊔ M * submoduleDep p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact depMembership_2
    · have h1 : (1 : idealMvPowerSeries K dep) ∈ (1 : Submodule K (idealMvPowerSeries K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨hIhy, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => qMemDep (mulMemDep (hA j hx) (hIhy hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2Impl, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1Impl, hy1, y2, hy2, hyyImpl⟩ := Submodule.mem_sup.1 (hy j)
    have hDepIdentity_7 : x1 ∈ submoduleDep p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hvImpl => mulMemDep (hIhy hu) hvImpl) hx1
    have e1 : y j * (x1 + x2Impl) = y1Impl * x1 + y2 * x1 + y j * x2Impl := by rw [← hyyImpl]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact pMemDep _ (mulMemDep_8 _ _ hy1 hx1) (by push_cast; linarith)
    · exact pMemDep _ (mulMemDep_10 M hy2 hDepIdentity_7) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hAddBound_15 hn])
    · exact pMemDep _ (mulMemDep_7 M (hc j) hx2) (by push_cast; nlinarith)

theorem aevalEqPow_4 (U : Fin 2 → idealMvPowerSeries K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem addBound_46 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem aevalMemDep {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → idealMvPowerSeries K dep) (hU : ∀ i, U i ∈ submoduleDep p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ submoduleDep p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aevalEqPow_4]
  refine Submodule.smul_mem _ _ (qMemDep (mulMemDep (powMemDep (hU 0) _) (powMemDep (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast addBound_46 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem powMemDep_3 (M : Submodule K (idealMvPowerSeries K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : idealMvPowerSeries K dep}
    (hu : u ∈ submoduleDep p dep K ω e) (hu' : u' ∈ submoduleDep p dep K ω e) (hd : u - u' ∈ M * submoduleDep p dep K ω 0) (n : ℕ) :
    u ^ n - u' ^ n ∈ M * submoduleDep p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ submoduleDep p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i mvPolynomialInProof_63 => qMemDep (mulMemDep (powMemDep hu i) (powMemDep hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 mvPolynomialInProof_63
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using mulMemDep_10 M hd hs

theorem aevalMemDep_2 (M : Submodule K (idealMvPowerSeries K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → idealMvPowerSeries K dep)
    (hU : ∀ i, U i ∈ submoduleDep p dep K ω e) (hU' : ∀ i, U' i ∈ submoduleDep p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * submoduleDep p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * submoduleDep p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aevalEqPow_4, aevalEqPow_4, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast addBound_46 hh hs
  refine add_mem (pMemDep M (mulMemDep_10 M (powMemDep_3 M he (hU 0) (hU' 0) (hd 0) _) (powMemDep (hU 1) _)) ?_)
    (pMemDep M (mulMemDep_7 M (powMemDep (hU' 0) _) (powMemDep_3 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

end aevalIdentity_36

section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem grpOverMemSubmoduleDep_7 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : grpOver p dep K f ∈ submoduleDep p dep K 1 δ :=
  SigDepTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep h0 hf)

theorem polynomialIdentity_10 {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem coeffEqWittVector_5 {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl

theorem grpOverEqCoeff_2 {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : Pt p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (grpOver p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (aevalIdentity p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [aevalIdentity, WittVector.coeff_mk]
  rw [grpOver, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (depEqCoeff (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem grpOverEqAevalIdentity {r m : ℕ} (l : LtImpl r) : grpOver p (arithmeticInProof_2 r m) K (X l) = (aevalIdentity p (arithmeticInProof_2 r m) K l).coeff 0 ^ p ^ m := by
  rw [grpOver, aeval_X]
  show (aevalIdentity p (arithmeticInProof_2 r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]

variable (K) in
def mvPolynomialInProof_760 (r : ℕ) : Fin 2 → MvPolynomial (LtImpl r) K := ![X LtImpl.a, X LtImpl.c - X LtImpl.a]
variable (K) in
def mvPolynomialInProof_902 (r : ℕ) : Fin 2 → MvPolynomial (LtImpl r) K := ![X LtImpl.coeffGt ^ r * X LtImpl.aevalEqCoeff, X LtImpl.eighthPowerDifference ^ r * X LtImpl.b0Impl]

theorem grpOverIdentity_37 {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p K r m) (grpOver p (depInProof 2 (m + 1)) K h) = grpOver p (arithmeticInProof_2 r m) K (aeval (mvPolynomialInProof_902 K r) h) := by
  have key : (ev K (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p K r m)).comp (grpOver p (depInProof 2 (m + 1)) K) =
      (grpOver p (arithmeticInProof_2 r m) K).comp (aeval (mvPolynomialInProof_902 K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, grpOverEqCoeff_2]
    fin_cases i
    · simp only [aevalIdentityCoeffGt, mvPolynomialInProof_902, Fin.zero_eta, Matrix.cons_val_zero]
      rw [coeffEqWittVector_5, map_mul, map_pow, ← coeffEqWittVector_5, ← coeffEqWittVector_5, map_mul, map_pow, grpOverEqAevalIdentity, grpOverEqAevalIdentity]
      ring
    · simp only [aevalIdentityCoeffGt, mvPolynomialInProof_902, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [coeffEqWittVector_5, map_mul, map_pow, ← coeffEqWittVector_5, ← coeffEqWittVector_5, map_mul, map_pow, grpOverEqAevalIdentity, grpOverEqAevalIdentity]
      ring
  exact DFunLike.congr_fun key h

theorem castRingHomEqMvPolynomial_6 (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (LtImpl r) K) = mvPolynomialInProof_760 K r 0 - mvPolynomialInProof_902 K r 0 := by
  simp [rel, mvPolynomialInProof_760, mvPolynomialInProof_902]

theorem castRingHomEqMvPolynomial_5 (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (LtImpl r) K) = mvPolynomialInProof_760 K r 1 - mvPolynomialInProof_902 K r 1 := by
  simp [rel, mvPolynomialInProof_760, mvPolynomialInProof_902]
  ring

theorem mvPolynomialEqRename_3 {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    mvPolynomialInProof_63 K d r h i = rename (fun y => (y, i)) (aeval (mvPolynomialInProof_760 K r) h) := by
  rw [polynomialIdentity_10, mvPolynomialInProof_63]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [mvPolynomialInProof_760]

theorem mvPolynomialIsHomogeneous_63 {r : ℕ} (j : Fin 2) : (mvPolynomialInProof_760 K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)

theorem mvPolynomialIsHomogeneous_82 {r : ℕ} (j : Fin 2) : (mvPolynomialInProof_902 K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)

theorem grpOverMemSubmoduleDep_33 {r m : ℕ} (j : Fin 2) : grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_760 K r j) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 1 := by
  simpa using grpOverMemSubmoduleDep_7 (p := p) (dep := arithmeticInProof_2 r m) (fun _ => Nat.le_add_left 1 m) (mvPolynomialIsHomogeneous_63 (K := K) (r := r) j)

theorem grpOverMemSubmoduleDep_37 {r m : ℕ} (j : Fin 2) : grpOver p (arithmeticInProof_2 r m) K (mvPolynomialInProof_902 K r j) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 ((r : ℝ) + 1) := by
  simpa using grpOverMemSubmoduleDep_7 (p := p) (dep := arithmeticInProof_2 r m) (fun _ => Nat.le_add_left 1 m) (mvPolynomialIsHomogeneous_82 (K := K) (r := r) j)

end copy

section cardFactorial
variable {p : ℕ} [Fact p.Prime]

theorem grpOverMemSubmodule_13 (hR : PrimeCharPCondition_15) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) :
    grpOver p (arithmeticInProof_2 r m) _ (aeval (mvPolynomialInProof_760 _ r) h) - grpOver p (arithmeticInProof_2 r m) _ (aeval (mvPolynomialInProof_902 _ r) h) ∈
      submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k * submoduleDep p (arithmeticInProof_2 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [polynomialIdentity_10, polynomialIdentity_10]
  refine aevalMemDep_2 _ (by positivity) _ _ (fun i => qMemDep (grpOverMemSubmoduleDep_33 i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => grpOverMemSubmoduleDep_37 i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show mvPolynomialInProof_760 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r ((fun i => i) ⟨0, by omega⟩) - mvPolynomialInProof_902 _ r ((fun i => i) ⟨0, by omega⟩) =
      mvPolynomialInProof_760 _ r 0 - mvPolynomialInProof_902 _ r 0 from rfl, ← castRingHomEqMvPolynomial_6]
    exact pMemSubmoduleDep_5 _ (hR p r m k 2 hk)
  · rw [show mvPolynomialInProof_760 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r ((fun i => i) ⟨1, by omega⟩) - mvPolynomialInProof_902 _ r ((fun i => i) ⟨1, by omega⟩) =
      mvPolynomialInProof_760 _ r 1 - mvPolynomialInProof_902 _ r 1 from rfl, ← castRingHomEqMvPolynomial_5, map_add]
    exact pMemSubmoduleDep_5 _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))

end cardFactorial

section qMemSubmoduleDep_18
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem qMemSubmoduleDep_18 {Q : idealMvPowerSeries K (arithmeticInProof_2 r m)} (ω : LtImpl r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.aevalEqCoeff}) A) (h2 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.b0Impl}) A)
    (h3 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.coeffGt}) B) (h4 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.eighthPowerDifference}) B)
    (h5 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ)) 0) :
    Q ∈ submoduleDep p (arithmeticInProof_2 r m) K ω (ω LtImpl.aevalEqCoeff * A + ω LtImpl.b0Impl * A + ω LtImpl.coeffGt * B + ω LtImpl.eighthPowerDifference * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω LtImpl.aevalEqCoeff * valuationLtOne_2 {LtImpl.aevalEqCoeff} x + ω LtImpl.b0Impl * valuationLtOne_2 {LtImpl.b0Impl} x + ω LtImpl.coeffGt * valuationLtOne_2 {LtImpl.coeffGt} x +
      ω LtImpl.eighthPowerDifference * valuationLtOne_2 {LtImpl.eighthPowerDifference} x + (∑ y, ω y) * valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω LtImpl.aevalEqCoeff) (SigDepTheory.valueNonneg_21 {LtImpl.aevalEqCoeff} x)
    have n2Impl := mul_nonneg (hω LtImpl.b0Impl) (SigDepTheory.valueNonneg_21 {LtImpl.b0Impl} x)
    have toNNRealSubmodule := mul_nonneg (hω LtImpl.coeffGt) (SigDepTheory.valueNonneg_21 {LtImpl.coeffGt} x)
    have powBoundInProof_3 := mul_nonneg (hω LtImpl.eighthPowerDifference) (SigDepTheory.valueNonneg_21 {LtImpl.eighthPowerDifference} x)
    have addLePow := mul_nonneg hS (SigDepTheory.valueNonneg_21 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ) x)
    by_cases hx : x ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference} : Finset (LtImpl r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : valuationLtOne_2 {LtImpl.aevalEqCoeff} (LtImpl.aevalEqCoeff : LtImpl r) = 1 := by simp [valuationLtOne_2]
        rw [this] at n1 ⊢; linarith
      · have : valuationLtOne_2 {LtImpl.b0Impl} (LtImpl.b0Impl : LtImpl r) = 1 := by simp [valuationLtOne_2]
        rw [this] at n2Impl ⊢; linarith
      · have : valuationLtOne_2 {LtImpl.coeffGt} (LtImpl.coeffGt : LtImpl r) = 1 := by simp [valuationLtOne_2]
        rw [this] at toNNRealSubmodule ⊢; linarith
      · have : valuationLtOne_2 {LtImpl.eighthPowerDifference} (LtImpl.eighthPowerDifference : LtImpl r) = 1 := by simp [valuationLtOne_2]
        rw [this] at powBoundInProof_3 ⊢; linarith
    · have : valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ) x = 1 := by
        show (if x ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ : Finset (LtImpl r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at addLePow ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine depIffSupport.2 fun a ha => ?_
  have e : asIdealEqP p (fun x => ω LtImpl.aevalEqCoeff * valuationLtOne_2 {LtImpl.aevalEqCoeff} x + ω LtImpl.b0Impl * valuationLtOne_2 {LtImpl.b0Impl} x + ω LtImpl.coeffGt * valuationLtOne_2 {LtImpl.coeffGt} x +
      ω LtImpl.eighthPowerDifference * valuationLtOne_2 {LtImpl.eighthPowerDifference} x + (∑ y, ω y) * valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ) x) a =
      ω LtImpl.aevalEqCoeff * asIdealEqP p (valuationLtOne_2 {LtImpl.aevalEqCoeff}) a + ω LtImpl.b0Impl * asIdealEqP p (valuationLtOne_2 {LtImpl.b0Impl}) a + ω LtImpl.coeffGt * asIdealEqP p (valuationLtOne_2 {LtImpl.coeffGt}) a +
      ω LtImpl.eighthPowerDifference * asIdealEqP p (valuationLtOne_2 {LtImpl.eighthPowerDifference}) a + (∑ y, ω y) * asIdealEqP p (valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.eighthPowerDifference}ᶜ)) a := by
    simp only [supportIdentity_5, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have k1Impl := mul_le_mul_of_nonneg_left (depIffSupport.1 h1 a ha) (hω LtImpl.aevalEqCoeff)
  have k2Impl := mul_le_mul_of_nonneg_left (depIffSupport.1 h2 a ha) (hω LtImpl.b0Impl)
  have k3 := mul_le_mul_of_nonneg_left (depIffSupport.1 h3 a ha) (hω LtImpl.coeffGt)
  have k4 := mul_le_mul_of_nonneg_left (depIffSupport.1 h4 a ha) (hω LtImpl.eighthPowerDifference)
  have k5 := mul_le_mul_of_nonneg_left (depIffSupport.1 h5 a ha) hS
  have := supportIdentitySumLeSumLe (p := p) hle a
  rw [e] at this
  linarith

end qMemSubmoduleDep_18

theorem submoduleLeSubmoduleUniv {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (submoduleInProof_26 m * (l + s)) + 2 * (submoduleInProof_26 m * (l + 2 * s * r)) ≤ submoduleUniv_3 r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : submoduleInProof_26 m * (l + 2 * s * r) ≤ submoduleInProof_26 m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (submoduleInProof_26 m * (l + s)) + 2 * (submoduleInProof_26 m * (l + 2 * s * r))
      ≤ 2 * (submoduleInProof_26 m * (l + s)) + 2 * (submoduleInProof_26 m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (submoduleInProof_26 m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (submoduleInProof_26 m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = submoduleUniv_3 r s l m := by unfold submoduleUniv_3; ring

def submoduleCoeffGt (r s l m : ℕ) (τ : LtImpl r → ℝ) : ℝ :=
  τ LtImpl.aevalEqCoeff * ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) + τ LtImpl.b0Impl * ((submoduleInProof_26 m * (l + s) : ℕ) : ℝ) +
    τ LtImpl.coeffGt * ((submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ) + τ LtImpl.eighthPowerDifference * ((submoduleInProof_26 m * (l + 2 * s * r) : ℕ) : ℝ)

def submoduleSpanInProof_7 (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : LtImpl r → ℝ) : Set (idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)) :=
  {Q | Q ∈ (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {grpOver_2 p _ r m LtImpl.maxLeRange ^ (submoduleInProof_26 m * (l - (2 * s + 1)))} ⊔
      submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k) * submoduleDep p (arithmeticInProof_2 r m) _ 1 (submoduleUniv_3 r s l m) ∧
    Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ 1 (submoduleUniv_3 r s l m) ∧ Q ∈ submoduleDep p (arithmeticInProof_2 r m) _ τ (submoduleCoeffGt r s l m τ)}

section depInProof_173
variable {p : ℕ} [Fact p.Prime]

theorem univInProof_27 (r m : ℕ) (j : Fin 2) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (aevalIdentityCoeffGt p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m j) := by
  have hu : ∀ y : LtImpl r, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (aevalIdentity p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) y) := fun y =>
    (depMembership_3 (n := m + 1) Finset.univ y m).of_eqImpl (by simp)
  fin_cases j
  · exact (((hu LtImpl.coeffGt).pow r).mul (hu LtImpl.aevalEqCoeff)).of_eqImpl (by push_cast; ring)
  · exact (((hu LtImpl.eighthPowerDifference).pow r).mul (hu LtImpl.b0Impl)).of_eqImpl (by push_cast; ring)

theorem subfieldMemSubmodule_6 (depInProof_134 : PrimeSubfieldCondition_19) (depInProof_136 : PrimeSubfieldCondition_24) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : submoduleUniv_3 r s l m ≤ k) (τ : LtImpl r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1))}
    (hx : x ∈ submoduleInProof_123 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p _ r m) x ∈
      Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (submoduleSpanInProof_7 p r s l m k τ) *
        submoduleDep p (arithmeticInProof_2 r m) _ 1 (2 * submoduleUniv_2 r s l m + ((r : ℝ) + 1) * δ) := by
  have hspImpl : submoduleInProof_123 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (submoduleSpanInProof_7 p r s l m k τ) *
        submoduleDep p (arithmeticInProof_2 r m) _ 1 (2 * submoduleUniv_2 r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨Pt, hE, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ := depInProof_134 p r s l m P hr hl hp hP
    have hK := depInProof_136 p r s l m k P Pt hr hl hp hk hP hE
    have coeffInProof_52 := qMemSubmoduleDep_18 (p := p) 1 (fun _ => zero_le_one) b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow
    have hKBound := submoduleLeSubmoduleUniv s l m hr
    have hEvalGtElim : Pt ∈ submoduleSpanInProof_7 p r s l m k τ := by
      refine ⟨hK, qMemDep coeffInProof_52 ?_, qMemSubmoduleDep_18 τ hτ b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (submoduleInProof_26 m * (l + s)) + 2 * (submoduleInProof_26 m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (submoduleUniv_3 r s l m : ℝ) := by
        exact_mod_cast hKBound
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : LtImpl r, grpOver_2 p _ r m y ∈ submoduleDep p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 1 := fun y => by
      show grpOver p (arithmeticInProof_2 r m) _ (X y) ∈ _
      simpa using grpOverMemSubmoduleDep_7 (p := p) (dep := arithmeticInProof_2 r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) y)
    have hab : grpOver_2 p _ r m LtImpl.coeffGt * grpOver_2 p _ r m LtImpl.eighthPowerDifference ∈ submoduleDep p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (1 + 1) :=
      mulMemDep (hX LtImpl.coeffGt) (hX LtImpl.eighthPowerDifference)
    have hCoeffBound_2 := SigDepTheory.depMemSubmoduleDep (p := p) (dep := arithmeticInProof_2 r m) (K := ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := aevalIdentityCoeffGt p _ r m) (univInProof_27 r m) hA
    rw [show (grpOver_2 p _ r m LtImpl.coeffGt * grpOver_2 p _ r m LtImpl.eighthPowerDifference) ^ submoduleUniv_2 r s l m * Pt *
        ev (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p _ r m) A =
        Pt * ((grpOver_2 p _ r m LtImpl.coeffGt * grpOver_2 p _ r m LtImpl.eighthPowerDifference) ^ submoduleUniv_2 r s l m *
          ev (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (depInProof 2 (m + 1)) (aevalIdentityCoeffGt p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span hEvalGtElim) (qMemDep (mulMemDep (powMemDep hab _) hCoeffBound_2) ?_)
    push_cast; linarith
  exact hspImpl hx

end depInProof_173

section existsMatrixDiagonal
variable {p : ℕ} [Fact p.Prime]

theorem toLinearMapMembership_2 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

theorem xMemArithmetic {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (idealMvPowerSeries K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n} {j : ℕ} {x : idealMvPowerSeries K fun _ : ι => n}
    (h1 : x ∈ submoduleDep p (fun _ : ι => n) K 1 k) (h2 : x ∈ submoduleDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      submoduleDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem submoduleDepBound_26 (depInProof_139 : PrimeSubmoduleCondition_2) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (submoduleDep p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 x).map (boxInProof_3 p _ d r m i).toLinearMap ≤
      submoduleDep p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (depInProof_139 p d r m k i).2.2 1 x Q hQ

theorem boxMemSubmodule_2 (depInProof_139 : PrimeSubmoduleCondition_2) (d r m k : ℕ) (i : Fin d) (S : Set (idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)))
    (a b : ℝ) {x : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)}
    (hx : x ∈ Submodule.span _ S * submoduleDep p (arithmeticInProof_2 r m) _ 1 a ⊔ submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k * submoduleDep p (arithmeticInProof_2 r m) _ 1 b) :
    boxInProof_3 p _ d r m i x ∈ Submodule.span _ ((boxInProof_3 p _ d r m i).toLinearMap '' S) * submoduleDep p (arithmeticInProof_59 d r m) _ 1 a ⊔
      submoduleInProof_128 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k * submoduleDep p (arithmeticInProof_59 d r m) _ 1 b := by
  obtain ⟨u, hu, v, hvImpl, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := toLinearMapMembership_2 (boxInProof_3 p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact xMemMul le_rfl (submoduleDepBound_26 depInProof_139 d r m k i a) this
  · exact xMemMul (depInProof_139 p d r m k i).1 (submoduleDepBound_26 depInProof_139 d r m k i b) (toLinearMapMembership_2 _ hvImpl)

theorem boxMemSubmodule (depInProof_139 : PrimeSubmoduleCondition_2) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)}
    (hQ : Q ∈ (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {grpOver_2 p _ r m LtImpl.maxLeRange ^ G} ⊔ submoduleInProof_76 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) r m k) *
      submoduleDep p (arithmeticInProof_2 r m) _ 1 x) :
    boxInProof_3 p _ d r m i Q ∈ (Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) {grpOver p (arithmeticInProof_59 d r m) _ (X (LtImpl.maxLeRange, i)) ^ G} ⊔
      submoduleInProof_128 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k) * submoduleDep p (arithmeticInProof_59 d r m) _ 1 x := by
  refine xMemMul ?_ (submoduleDepBound_26 depInProof_139 d r m k i x) (toLinearMapMembership_2 (boxInProof_3 p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (depInProof_139 p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, grpOver_2, (depInProof_139 p d r m k i).2.1, rename_X]

theorem depMembership_4 (d r m : ℕ) (y : LtImpl r × Fin d) :
    grpOver p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (X y) ∈ submoduleDep p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 1 := by
  simpa using grpOverMemSubmoduleDep_7 (p := p) (dep := arithmeticInProof_59 d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) y)

theorem prodMemSubfield {d r s l m κ k : ℕ} (τ : LtImpl r → ℝ)
    (hk : d * (submoduleUniv_3 r s l m + submoduleInProof_26 m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_59 d r m))
    (hg : ∀ i, g i ∈ submoduleDep p (arithmeticInProof_59 d r m) _ 1 (submoduleUniv_3 r s l m) ∧
      g i ∈ submoduleDep p (arithmeticInProof_59 d r m) _ (fun x => τ x.1) (submoduleCoeffGt r s l m τ) ∧
      g i ∈ (Submodule.span _ {grpOver p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (X (LtImpl.maxLeRange, i)) ^ (submoduleInProof_26 m * (l - (2 * s + 1)))} ⊔
        submoduleInProof_128 p _ d r m k) * submoduleDep p (arithmeticInProof_59 d r m) _ 1 (submoduleUniv_3 r s l m)) :
    ∏ i, g i ∈ submoduleInProof_180 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((submoduleInProof_26 m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (submoduleUniv_3 r s l m : ℝ) := Nat.cast_nonneg _
  have hValueEqZero_15 : (d : ℝ) * ((submoduleUniv_3 r s l m : ℝ) + ((submoduleInProof_26 m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)
      {grpOver p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (X (LtImpl.maxLeRange, i)) ^ (submoduleInProof_26 m * (l - (2 * s + 1)))} ≤
      submoduleDep p (arithmeticInProof_59 d r m) _ 1 ((submoduleInProof_26 m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (qMemDep (powMemDep (depMembership_4 d r m (LtImpl.maxLeRange, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)
      {grpOver p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (X (LtImpl.maxLeRange, i)) ^ (submoduleInProof_26 m * (l - (2 * s + 1)))} *
        submoduleDep p (arithmeticInProof_59 d r m) _ 1 (submoduleUniv_3 r s l m) ⊔ submoduleInProof_128 p _ d r m k * submoduleDep p (arithmeticInProof_59 d r m) _ 1 (submoduleUniv_3 r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (depMembership_23 (submoduleInProof_128 p _ d r m k) _ g (β := ((submoduleInProof_26 m * (l - (2 * s + 1)) : ℕ) : ℝ) + submoduleUniv_3 r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, grpOver p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (X (LtImpl.maxLeRange, i)) ^ (submoduleInProof_26 m * (l - (2 * s + 1))) =
      (∏ i, grpOver p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (X (mvPolynomialIffValuation r 0, i))) ^ germFilter d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine xMemArithmetic (rr := aevalAevalIdentity_8 p _ d r m) (τ := fun x => τ x.1) (γ := gam d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, grpOver p (arithmeticInProof_59 d r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (X (mvPolynomialIffValuation r j, i))) ^ germFilter d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hd0Impl hG]
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gam, submoduleCoeffGt]
    push_cast; ring
  · obtain ⟨u, hu, v, hvImpl, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (xMemMul ?_ (depBound (by nlinarith [mul_nonneg hd0Impl hG])) hu)
      (xMemMul (le_sup_right.trans le_sup_left) (depBound (by linarith)) hvImpl)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end existsMatrixDiagonal

theorem submoduleUnivBound {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (submoduleUniv_3 r s l m + 2 * submoduleUniv_2 r s l m + (r + 1) * δ) ≤ powEqMul d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : submoduleUniv_3 r s l m = 36 * (r ^ 4 * (submoduleInProof_26 m * (l + s))) := by unfold submoduleUniv_3; ring
  have hg : submoduleUniv_2 r s l m ≤ r ^ 4 * (submoduleInProof_26 m * l) := by
    unfold submoduleUniv_2
    calc submoduleInProof_26 m * ((r - 1) * l - s * r) ≤ submoduleInProof_26 m * (r * l) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (submoduleInProof_26 m * l) := by ring
      _ ≤ r ^ 4 * (submoduleInProof_26 m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (submoduleInProof_26 m * l) ≤ r ^ 4 * (submoduleInProof_26 m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (submoduleInProof_26 m * (l + s)) ≤ r ^ 4 * (submoduleInProof_26 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have liftInProof_38 : κ + 1 ≤ subgroupEquiv d κ (d + 1) := by
    unfold subgroupEquiv
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * subgroupEquiv d κ (d + 1) :=
    (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) liftInProof_38)
  have e2 : powEqMul d r s l m κ / 2 = d * (50 * (r ^ 4 * (submoduleInProof_26 m * (l + s + 1))) + 50 * r ^ 4 * subgroupEquiv d κ (d + 1)) := by
    unfold powEqMul
    rw [show 100 * d * r ^ 4 * (submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (submoduleInProof_26 m * (l + s + 1))) + 50 * r ^ 4 * subgroupEquiv d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

theorem submoduleUnivBound_2 {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (submoduleUniv_3 r s l m + submoduleInProof_26 m * (l - (2 * s + 1))) ≤ powEqMul d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : submoduleUniv_3 r s l m = 36 * (r ^ 4 * (submoduleInProof_26 m * (l + s))) := by unfold submoduleUniv_3; ring
  have h0 : submoduleInProof_26 m * (l - (2 * s + 1)) ≤ r ^ 4 * (submoduleInProof_26 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (submoduleInProof_26 m * (l + s)) ≤ r ^ 4 * (submoduleInProof_26 m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : powEqMul d r s l m κ = d * (100 * (r ^ 4 * (submoduleInProof_26 m * (l + s + 1))) + 100 * (r ^ 4 * subgroupEquiv d κ (d + 1))) := by
    unfold powEqMul; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

end MemComplMemFinsetProdTheory

open MemComplMemFinsetProdTheory in
theorem finrankBoundLeRfl : PrimeLocalResolutionDataCondition := by
  intro depInProof_135 hR depInProof_139 depInProof_134 depInProof_136 s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ hcert τ hτ
  obtain ⟨hr2Impl, -, hDep_14⟩ := depInProof_135 s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have hKBound : submoduleUniv_3 r s l m ≤ k := by omega
  have hk1Impl : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have honeImpl : grpOver p (arithmeticInProof_2 r m) _ (aeval (mvPolynomialInProof_760 _ r) h) ∈
      Submodule.span _ (submoduleSpanInProof_7 p r s l m k τ) * submoduleDep p (arithmeticInProof_2 r m) _ 1 (2 * submoduleUniv_2 r s l m + ((r : ℝ) + 1) * δ) ⊔
        submoduleInProof_76 p _ r m k * submoduleDep p (arithmeticInProof_2 r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := subfieldMemSubmodule_6 depInProof_134 depInProof_136 hr hl hrp hKBound τ hτ δ hcert
    rw [grpOverIdentity_37] at hE
    rw [← sub_add_cancel (grpOver p (arithmeticInProof_2 r m) _ (aeval (mvPolynomialInProof_760 _ r) h)) (grpOver p (arithmeticInProof_2 r m) _ (aeval (mvPolynomialInProof_902 _ r) h))]
    exact add_mem (Submodule.mem_sup_right (grpOverMemSubmodule_13 hR r m k hk1Impl h δ htd)) (Submodule.mem_sup_left hE)
  have hMinpolyIdentity_2 : grpOver p (arithmeticInProof_2 r m) _ (aeval (mvPolynomialInProof_760 _ r) h) ∈ submoduleDep p (arithmeticInProof_2 r m) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (δ * 1) := by
    rw [polynomialIdentity_10]; exact aevalMemDep zero_le_one _ (fun j => grpOverMemSubmoduleDep_33 j) h δ htd
  have hyi : ∀ i, grpOver p (arithmeticInProof_59 d r m) _ (mvPolynomialInProof_63 _ d r h i) =
      boxInProof_3 p _ d r m i (grpOver p (arithmeticInProof_2 r m) _ (aeval (mvPolynomialInProof_760 _ r) h)) := fun i => by
    rw [mvPolynomialEqRename_3]; exact ((depInProof_139 p d r m k i).2.1 _).symm
  have logHeightInProof_9 : grpOver p (arithmeticInProof_59 d r m) _ (mvPolynomialInProof_43 (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r h κ δ 0) =
      ∏ i, boxInProof_3 p _ d r m i (grpOver p (arithmeticInProof_2 r m) _ (aeval (mvPolynomialInProof_760 _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [mvPolynomialInProof_43]
  rw [logHeightInProof_9]
  have hg0 : (0 : ℝ) ≤ submoduleUniv_2 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ submoduleUniv_3 r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hValueNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hAevalEqNeZero := mul_nonneg hr0 hValueNonneg
  have coeffInProof_62 : ∀ i, Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ((boxInProof_3 p _ d r m i).toLinearMap '' submoduleSpanInProof_7 p r s l m k τ) ≤
      submoduleDep p (arithmeticInProof_59 d r m) _ 1 (submoduleUniv_3 r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (depInProof_139 p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (depMembership_23 (submoduleInProof_128 p _ d r m k) (fun i => Submodule.span _ ((boxInProof_3 p _ d r m i).toLinearMap '' submoduleSpanInProof_7 p r s l m k τ))
    (fun i => boxInProof_3 p _ d r m i (grpOver p (arithmeticInProof_2 r m) _ (aeval (mvPolynomialInProof_760 _ r) h)))
    (β := (submoduleUniv_3 r s l m : ℝ) + (2 * submoduleUniv_2 r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) coeffInProof_62
    (fun i => boxMemSubmodule_2 depInProof_139 d r m k i _ _ _ honeImpl) (fun i => (depInProof_139 p d r m k i).2.2 1 _ _ hMinpolyIdentity_2) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (submoduleUnivBound s l m κ δ hd hr hδ)
  push_cast at hb
  have univInvFun : ∏ i, Submodule.span (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) ((boxInProof_3 p _ d r m i).toLinearMap '' submoduleSpanInProof_7 p r s l m k τ) ≤
      submoduleInProof_180 p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) d r m k τ (gam d r s l m κ τ) (germFilter d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finset_prod] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine prodMemSubfield τ ((submoduleUnivBound_2 s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, hEuclideanDomainIdentity_2⟩ := hg (Finset.mem_univ i)
    rw [← hEuclideanDomainIdentity_2]
    exact ⟨(depInProof_139 p d r m k i).2.2 1 _ Q hQ.2.1, (depInProof_139 p d r m k i).2.2 τ _ Q hQ.2.2, boxMemSubmodule depInProof_139 d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, hvImpl, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (xMemMul (univInvFun.trans le_sup_left) (depBound ?_) hu) (xMemMul le_sup_right (depBound ?_) hvImpl)
  · nlinarith [mul_nonneg hd0Impl hK0]
  · nlinarith

end Arithmetic.A
