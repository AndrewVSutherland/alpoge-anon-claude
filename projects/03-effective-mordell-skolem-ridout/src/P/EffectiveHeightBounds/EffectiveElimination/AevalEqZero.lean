module
public import P.EffectiveHeightBounds.EffectiveElimination.WittStructureIntWittAdd

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

namespace DependentFrobeniusDefTheory

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)

theorem ringHomKer_21 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [CharP R p] {a b : ℕ} {x y : WittVector p R}
    (hx : x ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) a))
    (hy : y ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) b)) :
    x * y ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) (a + b)) := by
  rw [WittVector.mem_ker_truncate] at hx hy ⊢
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    WittVector.iterate_verschiebung_mul]
  generalize (WittVector.frobenius^[b] (x.shift a) * WittVector.frobenius^[a] (y.shift b)) = z
  generalize a + b = n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih i (by omega)

omit [Fintype ι] [DecidableEq ι] in
theorem wittVectorIdentity_152 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {m : ℕ}
    {y x : ι → WittVector p R}
    (h : ∀ l, WittVector.truncate m (y l) = WittVector.truncate m (x l))
    (G : MvPolynomial ι ℤ) :
    WittVector.truncate m (aeval y G) = WittVector.truncate m (aeval x G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f l hf => rw [map_mul, map_mul, map_mul, map_mul, hf, aeval_X, aeval_X, h]

theorem aevalMemMul_3 {R : Type} [CommRing R] (J : Ideal R) (y h : ι → R)
    (hh : ∀ l, h l ∈ J) (G : MvPolynomial ι ℤ) :
    aeval (y + h) G - aeval y G - ∑ j, aeval y (pderiv j G) * h j ∈ J * J := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    have e : aeval (y + h) (f + g) - aeval y (f + g) - ∑ j, aeval y (pderiv j (f + g)) * h j =
        (aeval (y + h) f - aeval y f - ∑ j, aeval y (pderiv j f) * h j) +
        (aeval (y + h) g - aeval y g - ∑ j, aeval y (pderiv j g) * h j) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact (J * J).add_mem hf hg
  | mul_X f l hf =>
    have hd : ∑ j, aeval y (pderiv j f) * h j ∈ J :=
      J.sum_mem fun j _ => J.mul_mem_left _ (hh j)
    have h1 : aeval (y + h) f - aeval y f ∈ J := by
      have := Ideal.mul_le_right hf
      have e : aeval (y + h) f - aeval y f =
          (aeval (y + h) f - aeval y f - ∑ j, aeval y (pderiv j f) * h j) +
            ∑ j, aeval y (pderiv j f) * h j := by ring
      rw [e]; exact J.add_mem this hd
    have hs : ∑ j, aeval y (pderiv j (f * X l)) * h j =
        (∑ j, aeval y (pderiv j f) * h j) * y l + aeval y f * h l := by
      have hX : ∀ j, aeval y (pderiv j (X l : MvPolynomial ι ℤ)) = if l = j then 1 else 0 := by
        intro j
        rw [pderiv_X]
        by_cases hj : l = j
        · subst hj; simp
        · simp [hj]
      calc ∑ j, aeval y (pderiv j (f * X l)) * h j
          = ∑ j, (aeval y (pderiv j f) * h j * y l + if l = j then aeval y f * h j else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hX j,
              aeval_X]
            split_ifs <;> ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq]; simp
    rw [hs]
    have e : aeval (y + h) (f * X l) - aeval y (f * X l) -
        ((∑ j, aeval y (pderiv j f) * h j) * y l + aeval y f * h l) =
        (aeval (y + h) f - aeval y f - ∑ j, aeval y (pderiv j f) * h j) * y l +
          (aeval (y + h) f - aeval y f) * h l := by
      simp only [map_mul, aeval_X, Pi.add_apply]; ring
    rw [e]
    exact (J * J).add_mem ((J * J).mul_mem_right _ hf) (Ideal.mul_mem_mul h1 (hh l))

theorem xLeEval (S : Type) [Field S] [CharP S p] (n : ℕ) (hn : 1 ≤ n)
    (y : Pt p ι S)
    (hy : ∀ i, aeval y (V.eqn i) ∈ RingHom.ker (WittVector.truncate (p := p) (R := S) n))
    (hΔ : IsUnit (aeval y V.Δ)) :
    ∃ h : Pt p ι S, (∀ l, h l ∈ RingHom.ker (WittVector.truncate (p := p) (R := S) n)) ∧
      ∀ i, aeval (y + h) (V.eqn i) ∈
        RingHom.ker (WittVector.truncate (p := p) (R := S) (n + 1)) := by
  set J := RingHom.ker (WittVector.truncate (p := p) (R := S) n)
  set M : Matrix V.dependent V.dependent (WittVector p S) :=
    Matrix.of fun i j => aeval y (pderiv (j : ι) (V.eqn i)) with hMdefImpl
  have hM : IsUnit M.det := by
    obtain ⟨c, hc⟩ := V.hMatrixDivisibility
    have e : aeval y (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det =
        M.det := by
      rw [show (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] WittVector p S)
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det =
          ((aeval y : MvPolynomial ι ℤ →ₐ[ℤ] WittVector p S) : MvPolynomial ι ℤ →+*
            WittVector p S) (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det
          from rfl, RingHom.map_det]
      rfl
    exact isUnit_of_dvd_unit ⟨aeval y c, by rw [← e, ← map_mul, ← hc]⟩ hΔ
  set e : V.dependent → WittVector p S := fun i => aeval y (V.eqn i) with he
  set v : V.dependent → WittVector p S := -(Matrix.mulVec M⁻¹ e) with hvImpl
  have hSubmoduleIdentity_5 : ∀ j, v j ∈ J := by
    intro j
    simp only [hvImpl, Pi.neg_apply, Matrix.mulVec, dotProduct]
    exact J.neg_mem (J.sum_mem fun k _ => J.mul_mem_left _ (hy k))
  set d : Pt p ι S := fun l => if hl : l ∈ V.dependent then v ⟨l, hl⟩ else 0 with hd
  have hDMemJ : ∀ l, d l ∈ J := by
    intro l
    by_cases hl : l ∈ V.dependent
    · simp only [hd, hl, dite_eq_left]; exact hSubmoduleIdentity_5 _
    · simp only [hd, hl, dite_eq_right, not_false_eq_true]; exact J.zero_mem
  refine ⟨d, hDMemJ, fun i => ?_⟩
  have hT := aevalMemMul_3 J y d hDMemJ (V.eqn i)
  have hlinImpl : ∑ j, aeval y (pderiv j (V.eqn i)) * d j = -e i := by
    have hZInProof : (Matrix.mulVec M v) i = -e i := by
      rw [hvImpl, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
        Matrix.one_mulVec]
      rfl
    rw [← hZInProof]
    simp only [Matrix.mulVec, dotProduct, hMdefImpl, Matrix.of_apply]
    calc ∑ j, aeval y (pderiv j (V.eqn i)) * d j
        = ∑ j ∈ V.dependent, aeval y (pderiv j (V.eqn i)) * d j :=
          (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
            simp only [hd, hj, dite_eq_right, not_false_eq_true, mul_zero]).symm
      _ = ∑ j : V.dependent, aeval y (pderiv (j : ι) (V.eqn i)) * d j :=
          (Finset.sum_coe_sort V.dependent _).symm
      _ = _ := Finset.sum_congr rfl fun j _ => by simp only [hd, j.2, dite_eq_left, Subtype.coe_eta]
  rw [hlinImpl] at hT
  have hsq : J * J ≤ RingHom.ker (WittVector.truncate (p := p) (R := S) (n + 1)) := by
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    have := ringHomKer_21 ha hb
    rw [WittVector.mem_ker_truncate] at this ⊢
    intro k hk; exact this k (by omega)
  have e2 : aeval (y + d) (V.eqn i) = aeval (y + d) (V.eqn i) - aeval y (V.eqn i) - -e i := by
    simp only [he]; ring
  rw [e2]
  exact hsq hT

theorem isPointEqCoeff (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
    (x : Pt p ι S) (h0 : ∀ i, (aeval x (V.eqn i)).coeff 0 = 0)
    (h1 : ∀ i, (aeval x (V.eqn i)).coeff 1 = 0) (hΔ : IsUnit ((aeval x V.Δ).coeff 0)) :
    ∃ y : Pt p ι S, V.IsPointInProof y ∧
      ∀ l, (y l).coeff 0 = (x l).coeff 0 ∧ (y l).coeff 1 = (x l).coeff 1 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  let good : ℕ → Pt p ι S → Prop := fun n y =>
    (∀ i, aeval y (V.eqn i) ∈ RingHom.ker (WittVector.truncate (p := p) (R := S) n)) ∧
      ∀ l, WittVector.truncate 2 (y l) = WittVector.truncate 2 (x l)
  have isUnitIdentity : ∀ y : Pt p ι S, (∀ l, WittVector.truncate 2 (y l) = WittVector.truncate 2 (x l)) →
      IsUnit (aeval y V.Δ) := by
    intro y hy
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    have := congrArg (fun w => w.coeff (0 : Fin 2)) (wittVectorIdentity_152 hy V.Δ)
    simp only [WittVector.coeff_truncate] at this
    rw [show ((0 : Fin 2) : ℕ) = 0 from rfl] at this
    rw [this]; exact hΔ.ne_zero
  have step : ∀ k (y : Pt p ι S), good (k + 2) y → ∃ y' : Pt p ι S, good (k + 3) y' ∧
      ∀ l, WittVector.truncate (k + 2) (y' l) = WittVector.truncate (k + 2) (y l) := by
    intro k y hy
    obtain ⟨h, hh, hnew⟩ := xLeEval p V S (k + 2) (by omega) y hy.1 (isUnitIdentity y hy.2)
    have edgeInProof_6 : ∀ m ≤ k + 2, ∀ l, WittVector.truncate m ((y + h) l) =
        WittVector.truncate m (y l) := by
      intro m hm l
      have hz : WittVector.truncate m (h l) = 0 := by
        have := hh l
        rw [WittVector.mem_ker_truncate] at this
        exact (RingHom.mem_ker).1
          ((WittVector.mem_ker_truncate _ _).2 fun i hi => this i (by omega))
      rw [Pi.add_apply, map_add, hz, add_zero]
    refine ⟨y + h, ⟨hnew, fun l => ?_⟩, edgeInProof_6 (k + 2) le_rfl⟩
    rw [edgeInProof_6 2 (by omega), hy.2 l]
  choose! f hf hfkImpl using step
  let sq : ℕ → Pt p ι S := fun k => Nat.rec x (fun k y => f k y) k
  have hAddEqIterateSuccApply : ∀ k, sq (k + 1) = f k (sq k) := fun k => rfl
  have powBoundInProof_195 : ∀ k, good (k + 2) (sq k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i => (WittVector.mem_ker_truncate _ _).2 fun j hj => ?_, fun l => rfl⟩
      interval_cases j
      · exact h0 i
      · exact h1 i
    | succ k ih => rw [hAddEqIterateSuccApply]; exact hf k _ ih
  have hCoeffIdentity_90 : ∀ j k, j ≤ k → ∀ l, (sq k l).coeff j = (sq j l).coeff j := by
    intro j k hjk l
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hjk ih =>
      rw [← ih, hAddEqIterateSuccApply]
      have := congrArg (fun w => w.coeff (⟨j, by omega⟩ : Fin (k + 2))) (hfkImpl k (sq k) (powBoundInProof_195 k) l)
      simpa only [WittVector.coeff_truncate] using this
  let z : Pt p ι S := fun l => WittVector.mk p fun j => (sq j l).coeff j
  have hDependent : ∀ N l,
      WittVector.truncate (N + 1) (z l) = WittVector.truncate (N + 1) (sq N l) := by
    intro N l
    ext i
    simp only [WittVector.coeff_truncate, z, WittVector.coeff_mk]
    exact (hCoeffIdentity_90 i N (by omega) l).symm
  have hWittVectorIdentity_23 : ∀ l, WittVector.truncate 2 (z l) = WittVector.truncate 2 (x l) := by
    intro l
    rw [hDependent 1 l]
    ext i
    simp only [WittVector.coeff_truncate]
    have := congrArg (fun w => w.coeff (⟨i, by omega⟩ : Fin 2)) ((powBoundInProof_195 1).2 l)
    simpa only [WittVector.coeff_truncate] using this
  refine ⟨z, ⟨fun i => ?_, ?_⟩, fun l => ?_⟩
  · ext N
    have h1Impl := congrArg (fun w => w.coeff (⟨N, by omega⟩ : Fin (N + 1)))
      (wittVectorIdentity_152 (hDependent N) (V.eqn i))
    simp only [WittVector.coeff_truncate] at h1Impl
    rw [h1Impl, WittVector.zero_coeff]
    exact ((WittVector.mem_ker_truncate _ _).1 ((powBoundInProof_195 N).1 i)) N (by omega)
  · have := congrArg (fun w => w.coeff (0 : Fin 2)) (wittVectorIdentity_152 hWittVectorIdentity_23 V.Δ)
    simp only [WittVector.coeff_truncate] at this
    rw [show ((0 : Fin 2) : ℕ) = 0 from rfl] at this
    rw [this]; exact hΔ
  · have e0 := congrArg (fun w => w.coeff (0 : Fin 2)) (hWittVectorIdentity_23 l)
    have e1 := congrArg (fun w => w.coeff (1 : Fin 2)) (hWittVectorIdentity_23 l)
    simp only [WittVector.coeff_truncate] at e0 e1
    exact ⟨e0, e1⟩

omit [Fintype ι] [DecidableEq ι] in
theorem aevalIdentity_194 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : σ → A) (G : MvPolynomial σ ℤ) : φ (aeval g G) = aeval (fun i => φ (g i)) G := by
  rw [MvPolynomial.map_aeval, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem wittVectorEqCoeff_45 {S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
    (y : Pt p ι S) (l : ι) (n : ℕ) (hn : n < 2) :
    (WittVector.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y).toRingHom
      (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) l)).coeff n = (y l).coeff n := by
  rw [WittVector.map_coeff]
  simp only [aevalIdentity, WittVector.coeff_mk, hn, ↓reduceDIte]
  exact MvPolynomial.aeval_X (R := ResidueGeometry.PrimeFieldClosure p)
    (fun v : elimInr (fun _ : ι => 2) => (y v.1.1).coeff v.1.2) ⟨(l, n), hn⟩

omit [Fintype ι] [DecidableEq ι] in
theorem subfieldEqAeval_6 {S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S]
    (y : Pt p ι S) (G : MvPolynomial ι ℤ) (n : ℕ) (hn : n < 2) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y
      ((aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)) G).coeff n) = (aeval y G).coeff n := by
  have e1 : ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y
      ((aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)) G).coeff n) =
      (aeval (fun l => WittVector.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y).toRingHom
        (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) l)) G).coeff n := by
    rw [← aevalIdentity_194 (WittVector.map (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y).toRingHom),
      WittVector.map_coeff]
    rfl
  rw [e1, ← WittVector.coeff_truncate (n := 2) _ ⟨n, hn⟩,
    ← WittVector.coeff_truncate (n := 2) (aeval y G) ⟨n, hn⟩,
    aevalIdentity_194 (WittVector.truncate 2), aevalIdentity_194 (WittVector.truncate 2)]
  have e2 : (fun l => WittVector.truncate 2 (WittVector.map
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y).toRingHom
      (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) l))) = fun l => WittVector.truncate 2 (y l) := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact wittVectorEqCoeff_45 p y l i i.2
  rw [e2]

omit [Fintype ι] [DecidableEq ι] in
theorem subfieldEqCoeff_7 {S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (y : Pt p ι S)
    (v : elimInr (fun _ : ι => 2)) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y (X v) = (y v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X (R := ResidueGeometry.PrimeFieldClosure p)
    (fun v : elimInr (fun _ : ι => 2) => (y v.1.1).coeff v.1.2) v

omit [Fintype ι] [DecidableEq ι] in
theorem subfieldEqEval_4 {S : Type} [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (y : Pt p ι S)
    (Q : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p))) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y (mvPolynomialInProof_160 _ Q) =
      eval (fun l => (y l).coeff 1) (map (aeval fun l => (y l).coeff 0).toRingHom Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, eval_C]
    simp only [mvPolynomialInProof_160, coe_eval₂Hom, eval₂_C]
    change ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y (aeval (fun l => X (elimInr_2 l)) a) =
      aeval (fun l => (y l).coeff 0) a
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun i => ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y (X (elimInr_2 i))) =
        fun l => (y l).coeff 0 := funext fun l => subfieldEqCoeff_7 p y _
    rw [e]
  | add f g hf hg => rw [map_add, map_add, map_add, eval_add, hf, hg]
  | mul_X f l hf =>
    rw [map_mul, map_mul, map_mul, eval_mul, hf, map_X, eval_X]
    simp only [mvPolynomialInProof_160, coe_eval₂Hom, eval₂_X]
    rw [subfieldEqCoeff_7]
    rfl

theorem dependentEqZero {S : Type} [Field S] (a : V.dependent → ι → S)
    (c : V.dependent → S) (hdetImpl : (Matrix.of fun i j : V.dependent => a i j).det ≠ 0)
    (t : ι → S) :
    ∃ u : ι → S, (∀ l ∉ V.dependent, u l = t l) ∧ ∀ i, ∑ j, a i j * u j + c i = 0 := by
  classical
  set M : Matrix V.dependent V.dependent S := Matrix.of fun i j : V.dependent => a i j
  set r : V.dependent → S := fun i =>
    -(c i + ∑ j ∈ Finset.univ.filter (· ∉ V.dependent), a i j * t j)
  set v := M⁻¹.mulVec r
  refine ⟨fun l => if h : l ∈ V.dependent then v ⟨l, h⟩ else t l, fun l hl => by simp [hl],
    fun i => ?_⟩
  have hZInProof : M.mulVec v = r := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetImpl),
      Matrix.one_mulVec]
  have hi := congrFun hZInProof i
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at hi
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V.dependent)]
  have e1 : ∑ j ∈ Finset.univ.filter (· ∈ V.dependent),
      a i j * (if h : j ∈ V.dependent then v ⟨j, h⟩ else t j) = ∑ j : V.dependent, a i j * v j := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort V.dependent]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  have e2 : ∑ j ∈ Finset.univ.filter (· ∉ V.dependent),
      a i j * (if h : j ∈ V.dependent then v ⟨j, h⟩ else t j) =
      ∑ j ∈ Finset.univ.filter (· ∉ V.dependent), a i j * t j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.mem_filter.1 hj).2]
  rw [e1, e2, hi]
  simp only [r]
  ring

theorem aevalEqZero_24 (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
    (hA : ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p ι S), V.IsPointInProof x →
      ev (ResidueGeometry.PrimeFieldClosure p) _ x A = 0) (k : ℕ)
    (Q : MvPolynomial ι (MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p)))
    (B : V.dependent → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
    (hQ : ∀ m ∈ Q.support, ∀ j ∈ V.dependent, m j = 0)
    (h : V.subfieldInProof_11 p ^ k * A = mvPolynomialInProof_160 _ Q + ∑ i, B i * (V.evalEqZero_4 p i).coeff 1) (m : ι →₀ ℕ)
    (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : ι → S)
    (hx : ∀ i, aeval x (V.eqn i) = 0) (hΔ : aeval x V.Δ ≠ 0) : aeval x (Q.coeff m) = 0 := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective p
  have : Infinite S := Infinite.of_injective _ (algebraMap (ResidueGeometry.PrimeFieldClosure p) S).injective
  choose fMembership hpdeg hpeq using fun i => totalDegreeEqGrpOver p V i
  set a : V.dependent → ι → S := fun i j => aeval (fun l => x l ^ p) (pderiv j (V.eqn i))
  set c : V.dependent → S := fun i => aeval x (fMembership i)
  have hdetImpl : (Matrix.of fun i j : V.dependent => a i j).det ≠ 0 := by
    have e : (Matrix.of fun i j : V.dependent => a i j) =
        (aeval (fun l => x l ^ p) : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom.mapMatrix
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)) := by
      ext i j
      rfl
    rw [e, ← RingHom.map_det]
    intro h0
    have hd := map_dvd (aeval (fun l => x l ^ p) : MvPolynomial ι ℤ →ₐ[ℤ] S) V.hMatrixDivisibility
    have hfr : aeval (fun l => x l ^ p) V.Δ = (aeval x V.Δ) ^ p := by
      rw [← frobenius_def, aevalIdentity_194]
      rfl
    change aeval (fun l => x l ^ p)
      (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det = 0 at h0
    rw [h0, zero_dvd_iff, hfr] at hd
    exact hΔ (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 hd)
  set tgtInProof := map (aeval x : MvPolynomial ι (ResidueGeometry.PrimeFieldClosure p) →ₐ[ResidueGeometry.PrimeFieldClosure p] S).toRingHom Q
    with hQx
  have hallImpl : ∀ t : ι → S, eval t tgtInProof = 0 := by
    intro t
    obtain ⟨u, hu, aevalElim_16⟩ := dependentEqZero V a c hdetImpl t
    let z : Pt p ι S := fun l =>
      WittVector.mk p fun n => if n = 0 then x l else if n = 1 then u l else 0
    have hz0Impl : ∀ l, (z l).coeff 0 = x l := fun l => by simp [z]
    have hz1Impl : ∀ l, (z l).coeff 1 = u l := fun l => by simp [z]
    have hc0 : ∀ G : MvPolynomial ι ℤ, (aeval z G).coeff 0 = aeval x G := by
      intro G
      have h' := aevalIdentity_194 (WittVector.constantCoeff (p := p) (R := S)) z G
      have e : (fun i => WittVector.constantCoeff (p := p) (R := S) (z i)) = x := funext hz0Impl
      rw [e] at h'
      exact h'
    have h0 : ∀ i, (aeval z (V.eqn i)).coeff 0 = 0 := fun i => by rw [hc0, hx i]
    have integerInProof_26 : IsUnit ((aeval z V.Δ).coeff 0) := by rw [hc0]; exact isUnit_iff_ne_zero.2 hΔ
    have h1 : ∀ i, (aeval z (V.eqn i)).coeff 1 = 0 := by
      intro i
      rw [← subfieldEqAeval_6 p z _ 1 (by norm_num)]
      change ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) z ((V.evalEqZero_4 p i).coeff 1) = 0
      rw [hpeq i, map_add, map_sum, ← aevalElim_16 i]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, subfieldEqCoeff_7]
        simp only [elimInr_22, hz1Impl]
        congr 1
        have efImpl : (fun l => ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) z
            ((aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) l).coeff 0 ^ p ^ ((fun _ : ι => 2) l - 1))) =
            fun l => x l ^ p := by
          funext l
          rw [map_pow]
          simp only [aevalIdentity, WittVector.coeff_mk]
          rw [dite_eq_left_of_eq_true (eq_true (by norm_num : 0 < 2)),
            show p ^ (2 - 1) = p by norm_num]
          exact congrArg (· ^ p) ((subfieldEqCoeff_7 p z ⟨(l, 0), by norm_num⟩).trans (hz0Impl l))
        rw [grpOver, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, efImpl, ← algebraMap_int_eq,
          aeval_map_algebraMap]
      · have efImpl : (fun l => ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) z (X (elimInr_2 l))) = x :=
          funext fun l => (subfieldEqCoeff_7 p z _).trans (hz0Impl l)
        rw [mvPolynomialInProof_201, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, efImpl]
    obtain ⟨y, hy, hyz⟩ := isPointEqCoeff p V S z h0 h1 integerInProof_26
    have logHeightLeFinrank := congrArg (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y) h
    have hrel : ∀ i, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y ((V.evalEqZero_4 p i).coeff 1) = 0 :=
      fun i => by
        change ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) y
          ((aeval (aevalIdentity p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p)) (V.eqn i)).coeff 1) = 0
        rw [subfieldEqAeval_6 p y _ 1 (by norm_num), hy.1 i, WittVector.zero_coeff]
    rw [map_mul, hA S y hy, mul_zero, map_add, map_sum] at logHeightLeFinrank
    simp only [map_mul, hrel, mul_zero, Finset.sum_const_zero, add_zero] at logHeightLeFinrank
    rw [subfieldEqEval_4] at logHeightLeFinrank
    have hy0 : (fun l => (y l).coeff 0) = x := funext fun l => (hyz l).1.trans (hz0Impl l)
    have hy1 : (fun l => (y l).coeff 1) = u := funext fun l => (hyz l).2.trans (hz1Impl l)
    rw [hy0, hy1] at logHeightLeFinrank
    rw [eval, ← hQx] at logHeightLeFinrank
    rw [eval]
    refine (eval₂_congr (f := RingHom.id S) (p := tgtInProof) t u ?_).trans logHeightLeFinrank.symm
    intro l n hl hn
    have hNLeQ : n ∈ Q.support := by
      rw [mem_support_iff]
      intro h'
      apply hn
      rw [hQx, coeff_map, h', map_zero]
    have hOneLeLogDiscr : l ∉ V.dependent := fun hD => (Finsupp.mem_support_iff.1 hl) (hQ n hNLeQ l hD)
    exact (hu l hOneLeLogDiscr).symm
  have hAevalGtElim : tgtInProof = 0 := MvPolynomial.funext fun t => by rw [hallImpl t, map_zero]
  have := congrArg (fun q : MvPolynomial ι S => q.coeff m) hAevalGtElim
  simp only [hQx, coeff_map] at this
  simpa using this

end DependentFrobeniusDefTheory

end Arithmetic.AbelianHeights
