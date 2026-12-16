import P.NumberFieldHouses.HomogeneousProjections.Lift

noncomputable section
namespace Arithmetic.D

section General
variable {R σ : Type} [CommRing R]

theorem isWeightedHomogeneousIff (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem isWeightedHomogeneous {M : Type} [AddCommMonoid M] {w : σ → M} {φ ψ : MvPolynomial σ R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  have hmem : φ - ψ ∈ MvPolynomial.weightedHomogeneousSubmodule R w m :=
    Submodule.sub_mem _ ((MvPolynomial.mem_weightedHomogeneousSubmodule R w m φ).2 hφ)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule R w m ψ).2 hψ)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule R w m _).1 hmem

theorem isWeightedHomogeneousMvPolynomial {M : Type} [AddCommMonoid M] {w : σ → M} {φ : MvPolynomial σ R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) : (-φ).IsWeightedHomogeneous w m := by
  have hmem : -φ ∈ MvPolynomial.weightedHomogeneousSubmodule R w m :=
    Submodule.neg_mem _ ((MvPolynomial.mem_weightedHomogeneousSubmodule R w m φ).2 hφ)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule R w m _).1 hmem

theorem sumMemIsWeightedHomogeneous {M : Type} [AddCommMonoid M] {w : σ → M} {ι : Type} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) {m : M} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  have hmem : ∑ i ∈ s, φ i ∈ MvPolynomial.weightedHomogeneousSubmodule R w m :=
    Submodule.sum_mem _ fun i hi => (MvPolynomial.mem_weightedHomogeneousSubmodule R w m (φ i)).2 (h i hi)
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule R w m _).1 hmem

theorem pderivGtSingle {w : σ → ℤ} {φ : MvPolynomial σ R} {n : ℤ}
    (h : φ.IsWeightedHomogeneous w n) (i : σ) :
    (MvPolynomial.pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

end General

variable {K : Type} [Field K]

theorem mvPolynomialIdentity_134 (p : ℕ) (u : MatrixDetCondition K) :
    derivationInProof_12 p K u = MvPolynomial.pderiv ((1 : Fin 3), (0 : Fin 2)) u -
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ (p - 1) * MvPolynomial.pderiv ((1 : Fin 3), (1 : Fin 2)) u := by
  simp [derivationInProof_12]

theorem isWeightedHomogeneousGtSub_2 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {u : MatrixDetCondition K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) n) :
    (derivationInProof_12 p K u).IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) (n - a) := by
  have e0 : ((mvPolynomialEval a p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = a := by simp [mvPolynomialEval, submoduleExpSym]
  have e1 : ((mvPolynomialEval a p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * a := by simp [mvPolynomialEval, submoduleExpSym]
  have h0 := pderivGtSingle hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := pderivGtSingle hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (mvPolynomialEval a p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [mvPolynomialIdentity_134]
  refine isWeightedHomogeneous h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem isWeightedHomogeneousGtAdd_4 {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g u : MatrixDetCondition K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) e) (j : ℕ) :
    (inlGtInr (derivationInProof_12 p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (a : ℤ)) := by
  induction j with
  | zero =>
    have h := isWeightedHomogeneousGtSub_2 (K := K) hp a hu
    show (derivationInProof_12 p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := isWeightedHomogeneousGtSub_2 hp a hg
    have h1 := hg.mul (isWeightedHomogeneousGtSub_2 hp a ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (mvPolynomialEval a p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * derivationInProof_12 p K (inlGtInr (derivationInProof_12 p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : MatrixDetCondition K) * (derivationInProof_12 p K g * inlGtInr (derivationInProof_12 p K) g u (j + 1))).IsWeightedHomogeneous _ _
    refine isWeightedHomogeneous ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem projGtAdd {p : ℕ} (hp : 1 ≤ p) (a : ℕ) {g finsuppStrictBound u : MatrixDetCondition K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) eg)
    (hw : finsuppStrictBound.IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) (eg + a))
    (hu : u.IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) e) :
    (proj p (derivationInProof_12 p K) g finsuppStrictBound u).IsWeightedHomogeneous (fun v => (mvPolynomialEval a p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine sumMemIsWeightedHomogeneous _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((isWeightedHomogeneousMvPolynomial hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (mvPolynomialEval a p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (isWeightedHomogeneousGtAdd_4 hp a hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

theorem outPrime_34 : PrimeCharPCondition_134 := by
  intro p _ K _ _ a eg e g finsuppStrictBound u hg hw hu
  exact projGtAdd (Fact.out : p.Prime).one_lt.le a hg hw hu

end Arithmetic.D
